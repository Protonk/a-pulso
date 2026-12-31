(* A single instant, in dimensionless units. The four cells are
   [0,1] and [1,2] in each direction. No time stepping or viscosity. *)
open Waterworks

module T = Torque.Double
let velocity = T.release Float.sin Float.cos Float.pi
let near a b = assert (abs_float (a -. b) < 1e-11)

let integrate a f =
  let n = 2048 in
  let value = ref 0. in
  for i = 0 to n do
    let weight = if i = 0 || i = n then 1. else if i mod 2 = 0 then 2. else 4. in
    value := !value +. weight *. f (a +. float i /. float n)
  done;
  !value /. (3. *. float n)

(* Measure on the two internal cuts. Apply the same impulse at the
   face and at the two cell centres, keeping their difference. *)
let transfer s =
  let product (u,v) = u *. v in
  let x j = integrate j (fun y -> product (velocity s 1. y))
  and y i = integrate i (fun x -> product (velocity s x 1.)) in
  let a = x 0. and b = x 1. and c = y 0. and d = y 1. in
  let turn = T.twist a b c d in
  let offset =
    T.edge 0. a 0. c +. T.edge a 0. 0. d +.
    T.edge 0. b c 0. +. T.edge b 0. d 0.
  in
  near turn (-.s *. 32. /. (315. *. Float.pi));
  near (turn +. offset) 0.;
  turn, offset

(* An equal-mass sampling inside one disk. The sign theorem covers
   any probability measure supported there. Changing the point count
   tests the reported magnitude, which is a numerical approximation. *)
let disk s n =
  let coord i = (2. *. float i +. 1.) /. float n -. 1. in
  let count = ref 0 and speed = ref 0. in
  for j = 0 to n - 1 do
    for i = 0 to n - 1 do
      let a = coord i and b = coord j in
      if a *. a +. b *. b < 1. then begin
        let x = 3. /. 8. +. a /. 16. and y = 7. /. 8. +. b /. 16. in
        let u, _ = velocity s x y in
        assert (s *. u > 0.);
        incr count;
        speed := !speed +. u
      end
    done
  done;
  !speed /. float !count

let run name s =
  let turn, offset = transfer s and speed = disk s 256 in
  assert (abs_float (speed -. disk s 128) < 0.001);
  Printf.printf "%s    %+.9f    %+.9f    %+.6f\n" name turn offset speed;
  name, turn < 0., speed < 0.

let () =
  print_endline "Four square cells. Read rates at release.";
  print_endline "     Centre turn     Face offset     Disk speed in x";
  let rows = List.map (fun (name,s) -> run name s) ["A",1.; "B",-1.] in
  let histories = List.map (fun (name,_,_) -> name) rows in
  let answers = List.map (fun (name,negative,_) -> name,negative) rows in
  let ask read =
    let readings = List.map (fun (name,_,left) -> name,read left) rows in
    let result = Instrument.recover ~histories ~readings ~answers in
    assert (Instrument.check ~histories ~readings ~answers result);
    result
  in
  (* The disk lies wholly in the first cell in both preparations.
     Never use roundoff in an analytically zero integral as a signal. *)
  let masses = [1;0;0;0] in
  begin match ask (fun _ -> masses) with
  | Conflict (a,b) -> Printf.printf "Cell masses agree on %s and %s. Their turns disagree.\n" a b
  | Table _ -> failwith "The dose must start in the same cell"
  end;
  match ask (fun left -> masses,left) with
  | Table table when List.length table = 2 ->
      assert (List.for_all (fun ((_, left), negative) -> left <> negative) table);
      print_endline "On this pair, a disk moving right identifies the negative centre turn."
  | _ -> failwith "The sign of the horizontal reading must separate these two releases"
