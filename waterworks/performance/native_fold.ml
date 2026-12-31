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

(* Rank 2*i lies above exactly i cuts. Rank 2*i+1 is on cut i.
   A run on a cut can bridge the last strict launch before the run.
   Every other crossed cut uses the immediately preceding launch. *)
type plan = { ranks : bytes; starts : bytes }
let rank ranks j = Bytes.get_uint16_ne ranks (2*j)
let get starts i = Int32.to_int (Bytes.get_int32_ne starts (4*i))
let set starts i x = Bytes.set_int32_ne starts (4*i) (Int32.of_int x)

let spans ranks next visit =
  let before = ref (-1) in
  for j = 0 to Bytes.length ranks / 2 - 1 do
    let b = next j in
    let a = if j = 0 then b else rank ranks (j-1) in
    if a <> b then begin
      let direction = if a < b then 1 else -1 in
      if a land 1 <> 0 && !before >= 0 && (rank ranks !before < a) = (a < b) then
        visit (a/2) (a/2+1) !before j direction;
      let first = (min a b + 1) / 2 and stop = max a b / 2 in
      if first < stop then visit first stop (j-1) j direction;
      before := j-1
    end
  done

(* Reuse the differences for the final start addresses. The fixed
   inputs have at most 191*512 crossings, well inside signed int32. *)
let count cuts line =
  let ranks = Bytes.create (2 * Array.length line) and starts = Bytes.make (4*(faces+1)) '\000' in
  let save j =
    let x = line.(j) in
    let i = left cuts x in
    let r = 2*i + Bool.to_int (i < faces && cuts.(i) = x) in
    Bytes.set_uint16_ne ranks (2*j) r;
    r
  in
  spans ranks save (fun first stop _ _ _ ->
    set starts first (get starts first + 1);
    set starts stop (get starts stop - 1));
  let size = ref 0 and total = ref 0 in
  for i = 0 to faces-1 do
    size := !size + get starts i;
    set starts i !total;
    total := !total + !size
  done;
  set starts faces !total;
  { ranks; starts }

(* Allocate only the final records and a private cursor per cut.
   Both the coordinate searches and the counts belong to the first pass. *)
let emit { ranks; starts } =
  let cursor = Bytes.copy starts and out = Bytes.create (stride * get starts faces) in
  spans ranks (rank ranks) (fun first stop from dest direction ->
    for i = first to stop-1 do
      let address = get cursor i in
      set cursor i (address+1);
      let k = stride*address in
      Bytes.set_int32_le out k (Int32.of_int (i+1));
      Bytes.set_int32_le out (k+4) (Int32.of_int from);
      Bytes.set_int32_le out (k+8) (Int32.of_int dest);
      Bytes.set_int32_le out (k+12) (Int32.of_int direction)
    done);
  out

let direct cuts line = emit (count cuts line)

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

let time_sweep cuts line =
  (* Only the isolated emission uses this prepared plan. The direct
     measurement repeats count, allocation and emission on every call. *)
  let plan = count cuts line in
  let task name kernel input = name, (fun () -> ignore (Sys.opaque_identity (kernel input))) in
  time [task "exhaustive" (exhaustive cuts) line;
        task "range" (range cuts) line;
        task "direct" (direct cuts) line;
        task "count" (count cuts) line;
        task "emit" emit plan] ()

(* Compare buffer payloads as in placement.js. The range scatter uses
   native integers for its offsets and doubles its initial 32 records. *)
let buffers name events plan =
  let output = events*stride and cursor = Bytes.length plan.starts in
  let saved = Bytes.length plan.ranks + cursor in
  let rec grow n = if n >= output then n else grow (2*n) in
  let capacity = grow (32*stride) in
  let scratch = capacity + (faces+1) * (Sys.word_size / 8) in
  printf "%s   %d ordered events checked, output %d B, direct scratch %d B (plan %d, cursor %d), \
          range scratch %d B plus discarded %d B\n%!"
    name events output (saved+cursor) saved cursor scratch (capacity - 32*stride)

let () =
  if Sys.int_size < 63 then invalid_arg "Use a 64-bit build";
  let rec options dir sweep timing = function
    | "--time" :: rest when not timing -> options dir sweep true rest
    | "--sweep" :: rest when not sweep -> options dir true timing rest
    | path :: rest when dir = None && not (String.starts_with ~prefix:"-" path) ->
        options (Some path) sweep timing rest
    | [] when Option.is_some dir -> Option.get dir,sweep,timing
    | _ -> invalid_arg "Usage: native_fold.exe DIR [--sweep] [--time]"
  in
  let dir,sweep,timing = options None false false (List.tl (Array.to_list Sys.argv)) in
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
  let standard = ["attached",513; "detached",513; "zigzag",513; "touch",64] in
  let extra = if not sweep then [] else
    List.map (fun k -> sprintf "span%d" k,513) [0;1;2;4;8;16;32;64;128;192;256;384] @
    ["narrow",513; "neutral",513; "boundary512",513; "boundary513",513] in
  let lines = List.map (fun (name,length) ->
    let line = floats (name ^ ".x.f64") length in
    let expected = read (name ^ ".events.i32") in
    let check label output =
      if Bytes.to_string output <> expected then failwith (name ^ " differs for " ^ label)
    in
    List.iter (fun (label,kernel) -> check label (kernel line)) kernels;
    let events = String.length expected / stride in
    if sweep then begin
      let plan = count cuts line in
      if get plan.starts faces <> events then failwith (name ^ " count differs");
      check "emit" (emit plan);
      check "repeated emit" (emit plan);
      check "direct" (direct cuts line);
      buffers name events plan
    end else
      printf "%s   %d ordered events checked across all three kernels\n%!" name events;
    name,line
  ) (standard @ extra) in
  if timing then begin
    if sweep then
      print_endline "Median CPU time, seven raw batches. Count builds a plan, emit reuses it, direct does both."
    else
      print_endline "Median CPU time including event allocation and ordering, seven raw batches per row.";
    List.iter (fun (name,line) ->
      print_endline name;
      if sweep then time_sweep cuts line else time kernels line
    ) lines
  end
