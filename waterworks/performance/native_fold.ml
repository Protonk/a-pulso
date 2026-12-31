(* Native control for fold.js. Read intact binary64 lines in launch
   order, with no precomputed ranks. Return the four little-endian
   signed 32-bit fields of each event in a fresh byte buffer. *)
open Printf

let faces = 191 and stride = 16

type events = { mutable data : bytes; mutable used : int; offsets : int array }

let make ~point_first =
  { data = Bytes.create (32*stride); used = 0;
    offsets = if point_first then Array.make (faces+1) 0 else [||] }

let add out face from dest direction =
  let k = out.used in
  if k = Bytes.length out.data then begin
    let next = Bytes.create (2*k) in
    Bytes.blit out.data 0 next 0 k;
    out.data <- next
  end;
  if Array.length out.offsets > 0 then
    out.offsets.(face) <- out.offsets.(face) + stride;
  Bytes.set_int32_le out.data k (Int32.of_int face);
  Bytes.set_int32_le out.data (k+4) (Int32.of_int from);
  Bytes.set_int32_le out.data (k+8) (Int32.of_int dest);
  Bytes.set_int32_le out.data (k+12) (Int32.of_int direction);
  out.used <- k+stride

(* Point-first traversals scatter stably so launches stay in order. *)
let finish out =
  let offsets = out.offsets in
  if Array.length offsets = 0 || out.used = 0 then Bytes.sub out.data 0 out.used
  else begin
    let start = ref 0 in
    for face = 1 to faces do
      let length = offsets.(face) in
      offsets.(face) <- !start;
      start := !start + length
    done;
    let result = Bytes.create out.used in
    for i = 0 to out.used / stride - 1 do
      let k = i*stride in
      let face = Int32.to_int (Bytes.get_int32_le out.data k) in
      Bytes.blit out.data k result offsets.(face) stride;
      offsets.(face) <- offsets.(face) + stride
    done;
    result
  end

let exhaustive (cuts : float array) line =
  let out = make ~point_first:false in
  for i = 0 to faces-1 do
    let cut = cuts.(i) and last = ref 0 and from = ref (-1) in
    for j = 0 to Array.length line - 1 do
      let x = line.(j) in
      if x <> cut then begin
        let side = if x > cut then 1 else -1 in
        if side * !last < 0 then add out (i+1) !from j side;
        last := side;
        from := j
      end
    done
  done;
  finish out

(* Number of cuts strictly below x. The last possible rank is faces. *)
let left (cuts : float array) x =
  let lo = ref 0 and hi = ref faces in
  while !lo < !hi do
    let mid = (!lo + !hi) / 2 in
    if cuts.(mid) < x then lo := mid+1 else hi := mid
  done;
  !lo

let range cuts line =
  let out = make ~point_first:true in
  let a = ref (left cuts line.(0)) and before = ref (-1) in
  for j = 1 to Array.length line - 1 do
    let prev = line.(j-1) and x = line.(j) in
    if x <> prev then begin
      let b = left cuts x and rising = x > prev in
      let direction = if rising then 1 else -1 in
      (* Only a departure from a cut can reach past the previous point. *)
      let touch = !a < faces && cuts.(!a) = prev in
      if touch && !before >= 0 && (line.(!before) < prev) = rising then
        add out (!a+1) !before j direction;
      let first = if rising then !a + Bool.to_int touch
        else b + Bool.to_int (b < faces && cuts.(b) = x) in
      let stop = if rising then b else !a in
      for i = first to stop-1 do add out (i+1) (j-1) j direction done;
      before := j-1;
      a := b
    end
  done;
  finish out

(* Six 32-bit words per row, bit zero of the first word means face 1.
   Row k contains the first k cuts, independent of the launch line. *)
let words = (faces+31) / 32
let prefixes = Array.init ((faces+1)*words) (fun k ->
  let count = max 0 (min 32 (k / words - 32 * (k mod words))) in
  (1 lsl count) - 1)

(* The 32 single bits have distinct residues modulo 37. This gives
   a small bit-index table even on OCaml 5 before Int.trailing_zeros. *)
let bit_index =
  let table = Array.make 37 (-1) in
  for i = 0 to 31 do
    let k = (1 lsl i) mod 37 in
    assert (table.(k) = -1);
    table.(k) <- i
  done;
  table

let masks cuts line =
  let out = make ~point_first:true in
  let pos = Array.make words 0 and neg = Array.make words 0 and before = ref (-1) in
  for j = 0 to Array.length line - 1 do
    let x = line.(j) in
    if j = 0 || x <> line.(j-1) then begin
      let n = left cuts x in
      let lo = n*words and hi = (n + Bool.to_int (n < faces && cuts.(n) = x))*words in
      for w = 0 to words-1 do
        let plus = prefixes.(lo+w) and minus = prefixes.(faces*words+w) lxor prefixes.(hi+w) in
        let changed = ref ((plus land neg.(w)) lor (minus land pos.(w))) in
        (* On a neutral sample both bits are clear. Retain the old side. *)
        pos.(w) <- plus lor (pos.(w) land lnot minus);
        neg.(w) <- minus lor (neg.(w) land lnot plus);
        while !changed <> 0 do
          let bit = !changed land (- !changed) in
          let i = 32*w + bit_index.(bit mod 37) in
          let from = if line.(j-1) = cuts.(i) then !before else j-1 in
          add out (i+1) from j (if plus land bit <> 0 then 1 else -1);
          changed := !changed lxor bit
        done
      done;
      before := j-1
    end
  done;
  finish out

(* Like time.js, warm up each variant and rotate the starting kernel. *)
let time kernels line =
  let sample kernel count =
    let start = Sys.time () in
    for _ = 1 to count do ignore (Sys.opaque_identity (kernel line)) done;
    Sys.time () -. start
  in
  let warm (name,kernel) =
    let rec batch n = if n >= 65536 || sample kernel n >= 0.020 then n else batch (2*n) in
    name,kernel,batch 1,Array.make 7 0.
  in
  let rows = Array.of_list (List.map warm kernels) in
  let n = Array.length rows in
  for trial = 0 to 6 do
    for i = 0 to n-1 do
      let _,kernel,count,raw = rows.((i+trial) mod n) in
      raw.(trial) <- sample kernel count
    done
  done;
  Array.iter (fun (name,_,count,raw) ->
    let sorted = Array.copy raw in
    Array.sort Float.compare sorted;
    printf "%-10s %10.3f us/line %6d iterations   CPU s" name (1e6 *. sorted.(3) /. float count) count;
    Array.iter (printf " %.6f") raw;
    printf "\n%!"
  ) rows

let () =
  if Sys.int_size < 63 then invalid_arg "Use a 64-bit build";
  let dir,timing = match Array.to_list Sys.argv with
    | [_; "--time"; dir] | [_; dir; "--time"] -> dir,true
    | [_; dir] when dir <> "--time" -> dir,false
    | _ -> invalid_arg "Usage: native_fold.exe DIR [--time]"
  in
  let read file = In_channel.with_open_bin (Filename.concat dir file) In_channel.input_all in
  let floats file length =
    let s = read file in
    if String.length s <> 8*length then failwith ("Wrong coordinate count in " ^ file);
    let xs = Array.init length (fun i -> Int64.float_of_bits (String.get_int64_le s (8*i))) in
    if not (Array.for_all Float.is_finite xs) then failwith ("Nonfinite coordinate in " ^ file);
    xs
  in
  let cuts = floats "cuts.f64" faces in
  for i = 1 to faces-1 do
    if cuts.(i-1) >= cuts.(i) then failwith "Expected strictly increasing cuts"
  done;
  let kernels = ["exhaustive",exhaustive cuts; "range",range cuts; "masks",masks cuts] in
  let lines = List.map (fun (name,length) ->
    let line = floats (name ^ ".x.f64") length in
    let expected = read (name ^ ".events.i32") in
    List.iter (fun (label,kernel) ->
      if Bytes.to_string (kernel line) <> expected then failwith (name ^ " differs for " ^ label)
    ) kernels;
    printf "%s   %d ordered events checked across all three kernels\n%!" name (String.length expected / stride);
    name,line
  ) ["attached",513; "detached",513; "zigzag",513; "touch",64] in
  if timing then begin
    print_endline "Median CPU time including event allocation and ordering, seven raw batches per row.";
    List.iter (fun (name,line) ->
      print_endline name;
      time kernels line
    ) lines
  end
