(* Start at Water.Labels' exact tie with P above Q, one unit each.
   Bit zero acts first. E (0) stretches the upper cell by 3/2 and the
   lower by 1/2. M (1) reverses those factors. Restore two equal cells
   after every stretch. Read the final amount of P in the upper cell. *)
open Printf

(* At depth i a cell spans h = 2^i units. In the ordered run x measures
   the P/Q interface from the surface. The next ruler has twice as many
   units. Keep x even when P covers the whole upper cell. *)
let stretch h x m =
  if m then (if x <= h then x else 3*x - 2*h)
  else (if x <= h then 3*x else x + 2*h)

let rec advance h x size word =
  if h = size then x
  else advance (2*h) (stretch h x (word land 1 = 1)) size (word lsr 1)

let direct size word = min size (advance 1 1 size word)

(* In the homogeneous control the upper and lower P numerators always
   differ by one. Averaging the two on M subtracts one on the new ruler. *)
let rec mixed h upper size word =
  if h = size then upper
  else mixed (2*h) (2*upper - (word land 1)) size (word lsr 1)

(* Independent check by cutting stretched pieces at both recipient
   boundaries. Concentration is p/h. In the ordered run emit the two
   colours separately, in the mixed run one uniform piece per source. *)
let split ~ordered h (a,b) m =
  let cell = 2*h and top = ref 0 in
  let p = Array.make 2 0 and q = Array.make 2 0 in
  let pour width concentration =
    let bottom = !top + width in
    for i = 0 to 1 do
      let overlap = max 0 (min bottom ((i+1)*cell) - max !top (i*cell)) in
      let carried = overlap * concentration in
      assert (carried mod h = 0);
      p.(i) <- p.(i) + carried / h;
      q.(i) <- q.(i) + overlap - carried / h
    done;
    top := bottom
  in
  let source weight amount =
    if ordered then begin
      pour (weight * amount) h;
      pour (weight * (h-amount)) 0
    end else pour (weight*h) amount
  in
  let upper,lower = if m then 1,3 else 3,1 in
  source upper a;
  source lower b;
  assert (!top = 2*cell && p.(0) + p.(1) = upper*a + lower*b);
  Array.iteri (fun i x -> assert (x >= 0 && q.(i) >= 0 && x + q.(i) = cell)) p;
  assert (not ordered || q.(0) = 0 || p.(1) = 0);
  p.(0),p.(1)

(* Compute one interface per prefix. Updating in place leaves a single
   array of length 2^bits. Only the final answers can be capped. *)
let build bits =
  let table = Array.make (1 lsl bits) 1 in
  for i = 0 to bits-1 do
    let h = 1 lsl i in
    for word = 0 to h-1 do
      let x = table.(word) in
      table.(word) <- stretch h x false;
      table.(word+h) <- stretch h x true
    done
  done;
  table

let answers bits =
  let table = build bits in
  let size = Array.length table in
  for word = 0 to size-1 do table.(word) <- min size table.(word) done;
  table

let prefix size bits table word =
  let h = Array.length table in
  min size (advance h table.(word land (h-1)) size (word lsr bits))

(* Subtract across each dimension for the subset Möbius transform.
   Addition inverts it. A single vertex can also be replayed by summing
   just the coefficients whose masks it contains. *)
let transform bits combine input =
  let table = Array.copy input in
  for i = 0 to bits-1 do
    let bit = 1 lsl i in
    for word = 0 to Array.length table - 1 do
      if word land bit <> 0 then
        table.(word) <- combine table.(word) table.(word-bit)
    done
  done;
  table

let replay coeff word =
  let rec visit sum mask =
    if mask = 0 then sum + coeff.(0)
    else visit (sum + coeff.(mask)) ((mask-1) land word)
  in
  visit 0 word

let rec order word =
  if word = 0 then 0 else 1 + order (word land (word-1))

let coefficients bits values =
  let coeff = transform bits ( - ) values in
  let counts = Array.make (bits+1) 0 in
  Array.iteri (fun mask c ->
    if c <> 0 then begin
      let k = order mask in
      counts.(k) <- counts.(k) + 1
    end;
    assert (replay coeff mask = values.(mask))
  ) coeff;
  assert (transform bits ( + ) coeff = values);
  coeff, counts

let check bits =
  let size = 1 lsl bits and half = bits / 2 in
  let full = answers bits and short = build half in
  let control = Array.init size (mixed 1 1 size) in
  let minima = Array.init (bits+1) (fun depth -> Array.make (depth+1) max_int) in
  let rec visit depth h word keep mix =
    let x = advance 1 1 h word and a = mixed 1 1 h word in
    assert (keep = (min h x, max 0 (x-h)) && mix = (a,a-1));
    let k = order word in
    minima.(depth).(k) <- min minima.(depth).(k) (fst keep);
    if h = size then begin
      assert (prefix size half short word = fst keep && full.(word) = fst keep)
    end else
      List.iter (fun m ->
        visit (depth+1) (2*h) (if m then word+h else word)
          (split ~ordered:true h keep m) (split ~ordered:false h mix m)
      ) [false; true]
  in
  visit 0 1 0 (1,0) (1,0);
  let kept, counts = coefficients bits full and averaged, linear = coefficients bits control in
  let rec power3 n = if n = 0 then 1 else 3 * power3 (n-1) in
  Array.iteri (fun depth row ->
    let h = 1 lsl depth in
    Array.iteri (fun k smallest ->
      (* M first is the mask with its k lowest bits set. *)
      let first = (1 lsl k)-1 in
      assert (smallest = min h (power3 (depth-k)) && direct h first = smallest)
    ) row
  ) minima;
  let minima = minima.(bits) in
  Array.iteri (fun k smallest ->
    (* If the minimum covers the cell, all subsets also cover it. *)
    if k > 0 && smallest = size then assert (counts.(k) = 0);
    assert (linear.(k) = (if k = 0 then 1 else if k = 1 then bits else 0))
  ) minima;
  assert (averaged.(0) = size);
  for i = 0 to bits-1 do
    assert (averaged.(1 lsl i) = -(size lsr (i+1)))
  done;
  if bits = 8 then begin
    assert (counts = [|1;0;0;7;35;49;28;8;1|]);
    assert (kept.(size-1) = -330)
  end;
  let show a = String.concat " " (List.map string_of_int (Array.to_list a)) in
  printf "\n%d decisions, %d words. Amounts in units of 1/%d.\n" bits size size;
  printf "Minimum upper P for k M steps, k = 0..%d, M first attains each\n  %s\n" bits (show minima);
  printf "Nonzero coefficients by order, starting at zero\n  ordered %s\n  mixed   %s\n"
    (show counts) (show linear);
  printf "Full mask coefficient, ordered %d/%d, mixed %d/%d.\n%!"
    kept.(size-1) size averaged.(size-1) size;
  full

(* CPU timing, including the common input traversal and checksum.
   Use a fixed odd stride modulo 2^n to visit every word once per pass.
   Build times include allocation. Array sizes include one header word
   and exclude the common query stream and verification data. *)
let samples count run =
  let raw = Array.init 7 (fun _ ->
    let before = Sys.time () in
    for _ = 1 to count do ignore (Sys.opaque_identity (run ())) done;
    Sys.time () -. before)
  in
  let sorted = Array.copy raw in
  Array.sort Float.compare sorted;
  let log = String.concat " " (List.map (sprintf "%.6f") (Array.to_list raw)) in
  sorted.(3) /. float count, log

let time bits expected =
  let size = Array.length expected and half = bits / 2 in
  let keys = Array.init size (fun i -> (40503*i + 23) land (size-1)) in
  let checksum = Array.fold_left ( + ) 0 expected in
  let runs = (1 lsl 21) / size in
  let measure name bytes query =
    Array.iter (fun key -> assert (query key = expected.(key))) keys;
    let pass () =
      let total = ref 0 in
      for i = 0 to size-1 do
        total := !total + query keys.(i)
      done;
      !total
    in
    assert (pass () = checksum);
    let per_pass, log = samples runs pass in
    printf "%-7s %7d bytes   %7.2f ns/query   %d queries, CPU s   %s\n%!"
      name bytes (1e9 *. per_pass /. float size) (runs*size) log
  in
  let prepared name width make use =
    let builds = (1 lsl 20) lsr width in
    let elapsed, log = samples builds (fun () -> make width) in
    printf "%-7s build %10.3f us           %d builds, CPU s   %s\n"
      name (1e6 *. elapsed) builds log;
    let table = make width in
    measure name ((1 + Array.length table) * (Sys.word_size / 8)) (use table)
  in
  printf "Ordered P, table bytes, median CPU times and seven raw samples per row.\n";
  measure "direct" 0 (direct size);
  prepared "prefix" half build (prefix size half);
  prepared "full" bits answers Array.get

(* Exact port fixtures, headerless little-endian signed int32.
   A prefix stores the interface, never the clipped reading. *)
let export dir bits full =
  let write name values =
    let file = Filename.concat dir (sprintf "cube-%d.%s.i32" bits name) in
    let bytes = Bytes.create (4 * Array.length values) in
    Array.iteri (fun i x ->
      let packed = Int32.of_int x in
      if Int32.to_int packed <> x then invalid_arg "Cube fixture exceeds int32";
      Bytes.set_int32_le bytes (4*i) packed
    ) values;
    Out_channel.with_open_gen [Open_wronly; Open_creat; Open_excl; Open_binary] 0o644 file
      (fun oc -> output_bytes oc bytes)
  in
  write "prefix" (build (bits/2));
  write "answers" full;
  write "coefficients" (transform bits ( - ) full)

let () =
  (* The largest overlap products and subset sums for n <= 16
     fit in 63-bit OCaml integers. Timing alone uses floats. *)
  if Sys.int_size < 63 then invalid_arg "Use a 64-bit build";
  let mode = match Array.to_list Sys.argv with
    | [_] -> `Check
    | [_; "--time"] -> `Time
    | [_; "--export"; dir] -> `Export dir
    | _ -> invalid_arg "Usage: cube.exe [--time | --export DIR]"
  in
  List.iter (fun bits ->
    let full = check bits in
    match mode with
    | `Check -> ()
    | `Time -> time bits full
    | `Export dir -> export dir bits full
  ) [8;16]
