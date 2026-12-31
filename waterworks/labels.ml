(* Does an upper donor really cross? Compare every centre overlap
   in ordering.ml's deep trial with an integer sweep. Then prescribe
   a second stretch, once retaining the pieces and once mixing them. *)
open Waterworks
open Printf
module B = Basin

let ( +: ) = Int64.add
let ( -: ) = Int64.sub
let ( *: ) = Int64.mul
let n = 128
let denominator = Int64.shift_left 1L 57

let speeds swap =
  Array.init n (fun i ->
    let j = i mod 64 in
    let k = min j (63-j) in
    let k = if swap && i < 64 && (k = 1 || k = 2) then 3-k else k in
    (if i < 64 then 5L else 1L) +: (if k mod 4 < 2 then 0L else 2L))

type piece = { donor : int; recipient : int; width : int64 }

(* With q <= 2^57 and r/q <= 2/61, each first width is below 5q.
   A full column need not fit. Keep only the two remainders, advancing
   both at an exact tie. Audit every margin from the emitted pieces. *)
let split donors recipients =
  let m = Array.length donors and k = Array.length recipients in
  let rec cut i j left room pieces =
    let width = min left room in
    assert (width > 0L);
    let pieces = { donor = i; recipient = j; width } :: pieces in
    let i = if width = left then i+1 else i and j = if width = room then j+1 else j in
    if i = m || j = k then begin
      assert (i = m && j = k);
      List.rev pieces
    end else
      cut i j (if width = left then donors.(i) else left -: width)
        (if width = room then recipients.(j) else room -: width) pieces
  in
  let pieces = cut 0 0 donors.(0) recipients.(0) [] in
  let sent = Array.make m 0L and received = Array.make k 0L in
  List.iter (fun { donor; recipient; width } ->
    sent.(donor) <- sent.(donor) +: width;
    received.(recipient) <- received.(recipient) +: width
  ) pieces;
  assert (sent = donors && received = recipients);
  pieces

(* P and Q label provisional donors 62 and 63 at unit concentration.
   In the interval tested these two cover recipients 63 and 64.
   Only those recipients stretch, at fixed concentration. *)
let marks h d pieces =
  let local = Array.of_list (List.filter (fun p -> p.recipient = 63 || p.recipient = 64) pieces) in
  let add table i donor width =
    assert (donor = 62 || donor = 63);
    let row = table.(i) and j = donor-62 in
    row.(j) <- row.(j) +: width
  in
  let empty () = Array.make_matrix 2 2 0L in
  let first = empty () in
  Array.iter (fun p -> add first (p.recipient-63) p.donor p.width) local;
  let plus = max 0L d and minus = max 0L (Int64.neg d) in
  assert (first = [|[|h -: minus; minus|]; [|plus; h -: plus|]|]);

  (* In half units the factors 3/2 and 1/2 become 3 and 1.
     All local totals, including twice the depth, fit below 20q. *)
  let stretch factors =
    let cuts = [|2L *: h; 2L *: h|] in
    let mixed = empty () and ordered = empty () in
    let whole = Array.map (Int64.mul h) factors in
    List.iter (fun p ->
      (* For homogeneous recipients each new piece spans an integer
         multiple of h half units. No rounded concentrations. *)
      assert (Int64.rem p.width h = 0L);
      Array.iteri (fun j amount ->
        add mixed p.recipient (62+j) (Int64.div p.width h *: amount)
      ) first.(p.donor)
    ) (split whole cuts);
    let widths = Array.map (fun p -> factors.(p.recipient-63) *: p.width) local in
    List.iter (fun p ->
      add ordered p.recipient local.(p.donor).donor p.width
    ) (split widths cuts);
    List.iter (fun table ->
      Array.iter (fun row -> assert (row.(0) +: row.(1) = 2L *: h)) table;
      for j = 0 to 1 do
        let supply = factors.(0) *: first.(0).(j) +: factors.(1) *: first.(1).(j) in
        assert (table.(0).(j) +: table.(1).(j) = supply)
      done
    ) [mixed; ordered];
    mixed, ordered.(0).(0) -: mixed.(0).(0)
  in
  let e, keep_e = stretch [|3L; 1L|] and m, keep_m = stretch [|1L; 3L|] in
  let twice = Array.map (Int64.mul 2L) in
  assert (e.(0) = twice first.(0) && m.(1) = twice first.(1));
  assert (e.(1) = [|h +: d; h -: d|] && m.(0) = e.(1));
  assert (keep_e = 2L *: minus && keep_m = 2L *: plus);
  Int64.div keep_e 2L, Int64.div keep_m 2L

module Edges = Set.Make (struct type t = int * int let compare = compare end)

let exact v4 r q =
  assert (0L < q && q <= denominator && 0L < r && r <= q);
  assert (31L *: r >= q && 61L *: r <= 2L *: q);
  let h = 4L *: (q +: r) and d = 123L *: r -: 4L *: q in
  let donors = Array.map (fun v -> 4L *: q +: v *: r) v4 in
  let pieces = split donors (Array.make n h) in
  let edges = List.fold_left (fun set p ->
    Edges.add (p.donor,p.recipient) set) Edges.empty pieces in
  assert (Edges.cardinal edges = List.length pieces);
  edges, marks h d pieces

(* Read the actual support before damping. Even the smallest positive
   slice counts. The rational tie itself has no binary64 input. *)
let measured v4 limit =
  let v = Array.map (fun x -> Int64.to_float x /. 4.) v4 in
  let basin = B.make ~nx:3 ~ny:3 ~layers:n ~dx:1. (fun i _ ->
    let u = if i = 2 then Array.map (~-.) v else v in
    {h = 1.; u; v; dye = Array.make n 0.}) in
  let edges = ref Edges.empty in
  let overlap (s : B.slice) =
    if s.col = 1 && s.row = 1 then begin
      let edge = s.donor,s.recipient in
      assert (s.thickness > 0. && not (Edges.mem edge !edges));
      edges := Edges.add edge !edges
    end
  in
  let step = B.step ~limit ~mixing:(fun _ _ -> 0.) ~overlap basin in
  assert (step.dt = limit);
  !edges

let across edges =
  match Edges.mem (62,64) edges, Edges.mem (63,63) edges with
  | true, false -> "62->64"
  | false, true -> "63->63"
  | false, false -> "tie"
  | true, true -> assert false

let scan swap =
  let v4 = speeds swap in
  printf "\nPreparation %s. Positive pieces at the cut, numbered from zero.\n" (if swap then "B" else "A");
  printf "Input       Exact    Basin      Extra P in 63, ordered minus mixed (E, M)\n";
  let show label exact measured (e,m) =
    printf "%-10s  %-8s %-8s   %Ld  %Ld\n" label (across exact) measured e m
  in
  List.iter (fun (r,q) ->
    let edges, memory = exact v4 r q in
    show (sprintf "%Ld/%Ld" r q) edges "-" memory
  ) [1L,31L; 4L,123L; 2L,61L];
  let rounded = Int64.of_float (Float.ldexp (4. /. 123.) 57) in
  assert (123L *: rounded -: 4L *: denominator = 61L);
  let previous = ref None and missing = ref 0 and extra = ref 0 and affected = ref 0 in
  for i = -1024 to 1024 do
    let r = rounded +: Int64.of_int i in
    let expected, memory = exact v4 r denominator in
    let observed = measured v4 (Float.ldexp (Int64.to_float r) (-57)) in
    let state = Some (across expected, across observed) in
    if state <> !previous || abs i <= 1 then
      show (sprintf "%+d" i) expected (across observed) memory;
    previous := state;
    if not (Edges.equal expected observed) then incr affected;
    missing := !missing + Edges.cardinal (Edges.diff expected observed);
    extra := !extra + Edges.cardinal (Edges.diff observed expected)
  done;
  printf "All overlaps, 2049 dyadics. %d inputs differ, %d pieces missing, %d extra.\n"
    !affected !missing !extra

let () =
  printf "P marks donor 62 and Q marks 63. E stretches cell 63, M stretches 64.\n";
  printf "Amounts count units of 1/(4q) old slabs for r = R/q. Signed offsets use q = 2^57.\n";
  scan false;
  scan true
