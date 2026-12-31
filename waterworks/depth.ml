(* An isolated column with no horizontal transport. The hoop samples
   the velocity but never pushes. No state crosses between runs. *)
open Waterworks
module C = Column
module T = Torque.Double

let dt = 1. /. 120.
let h = 1.12
let wait = T.clock (0.09 *. h *. h) dt h
let ticks = 30

let exact q time =
  T.readout Float.pi (sqrt 2. -. 1.) q (exp (-49. *. time)) (exp (-81. *. time))

let near x y = assert (abs_float (x -. y) < 1e-12)
let clean v = if abs_float v < 1e-13 then 0. else v

type edit = Keep | Once of int | Every

let trial n q edit =
  let column = C.make n in
  let u = C.prepare column [7, 7. *. q; 9, 9. *. q] in
  let energy = C.energy column u in
  let damp = ref 0. and fit = ref 0. in
  let read () = C.read column Halves u in
  let refit () =
    let v = read () in
    fit := !fit +. C.refit column u;
    near (read ()) v
  in
  near (read ()) 0.;
  if edit = Once 0 then refit ();
  for i = 1 to ticks do
    let old = C.energy column u in
    C.damp column ~time:wait u;
    damp := !damp +. C.energy column u -. old;
    if edit = Every || edit = Once i then refit ()
  done;
  near (C.energy column u -. energy) (!damp +. !fit);
  (* After a refit only the first and third modes remain. The
     half-weighted contact sees only the first of these two. *)
  let first = match edit with Keep -> ticks | Once i -> i | Every -> 1 in
  let target = if n <= 4 then 0. else
    exact q (float first *. wait) *. exp (-. float (ticks-first) *. wait)
  in
  near (read ()) target;
  let smooth = C.read column Cosine u in
  if edit = Keep then near smooth 0.;
  read (), smooth, !fit

let () =
  Printf.printf "One column, %.2f s. Exact half-weighted contact %+.9f m/s.\n"
    (float ticks *. dt) (exact 0.05 (float ticks *. wait));
  print_endline "Slabs   Refit      Halves (m/s)   Cosine (m/s)   Refit energy (J/kg)";
  let run n edit =
    let label = match edit with
      | Keep -> "never" | Once i -> "at " ^ string_of_int i | Every -> "each"
    in
    let a,b,e = trial n 0.05 edit in
    let x,y,z = trial n (-0.05) edit in
    near a (-.x); near b (-.y); near e z;
    Printf.printf "%5d   %-7s    %+.9f    %+.9f    %+.9f\n"
      n label (clean a) (clean b) (clean e)
  in
  List.iter (fun n -> run n Keep) [2;4;8;16];
  List.iter (run 8) [Once 0; Once 1; Once 15; Once 30; Every]
