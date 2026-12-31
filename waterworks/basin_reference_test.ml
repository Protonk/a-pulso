open Waterworks
module B = Basin

(* Consume the Deno stream before checking it so a failed assertion
   never leaves a blocked writer. All entries are binary64 LE. *)
let reference () =
  let root = Option.value (Sys.getenv_opt "DUNE_SOURCEROOT") ~default:"." in
  let file = "basin_reference.js" in
  let js = List.find Sys.file_exists
    [Filename.concat root file; Filename.concat "waterworks" file; file] in
  let args = [|"deno"; "run"; "--cached-only"; "--no-config"; js; "--binary"|] in
  let ic = Unix.open_process_args_in "deno" args in
  let bytes = In_channel.input_all ic in
  if Unix.close_process_in ic <> Unix.WEXITED 0 then failwith "Deno basin reference failed";
  let pos = ref 0 in
  let take n = Array.init n (fun _ ->
    let x = String.get_int64_le bytes !pos in
    pos := !pos + 8;
    Int64.float_of_bits x)
  in
  take, (fun () -> assert (!pos = String.length bytes))

let near ?(eps=2e-12) name expected actual =
  if not (abs_float (actual -. expected) <= eps) then
    failwith (Printf.sprintf "%s expected %.16g, got %.16g" name expected actual)

let nx = 192 and ny = 96
let size = nx * ny and dx = 10. /. float nx
let dt = 1. /. 480. and ticks = 3
let area = dx *. dx

(* JS stores depth and the mean and half-difference of momenta.
   Recover actual velocities and dye mass for each half. *)
let column fields i j =
  let k = j*nx+i in
  let h = fields.(0).(k) in
  let velocities axis =
    let m = fields.(axis).(k) and s = fields.(axis+2).(k) in
    [|(m +. s) /. h; (m -. s) /. h|]
  in
  B.{ h; u = velocities 1; v = velocities 2; dye = [|fields.(5).(k); fields.(6).(k)|] }

let compare pool fields =
  for k = 0 to size-1 do
    let i = k mod nx and j = k / nx in
    let c = B.cell pool i j and expected = column fields i j in
    near "depth" expected.h c.h;
    Array.iter2 (near "x velocity") expected.u c.u;
    Array.iter2 (near "y velocity") expected.v c.v;
    Array.iter2 (near "dye") expected.dye c.dye
  done;
  let totals = B.inventory pool in
  let integrated i = area *. Array.fold_left (+.) 0. fields.(i) in
  near ~eps:2e-10 "volume" (integrated 0) totals.volume;
  near "x momentum" (integrated 1) totals.px;
  near "y momentum" (integrated 2) totals.py;
  near "total dye" 1.75 totals.mg

(* JS reports mass and contrast rates on the positive faces.
   Use each layer's own donor at the beginning of this step. *)
let transfer fields faces (t : B.transfer) =
  let k = t.j*nx+t.i and axis = if t.x_face then 0 else 2 in
  let sign = if t.slab = 0 then 1. else -1. in
  let q = faces.(axis).(k) +. sign *. faces.(axis+1).(k) in
  let volume = dx *. dt *. q /. 2. in
  let donor = if q > 0. then k else k + (if t.x_face then 1 else nx) in
  let h = fields.(0).(donor) and a = if t.x_face then 2 else 1 in
  let speed = (fields.(a).(donor) +. sign *. fields.(a+2).(donor)) /. h in
  near ~eps:1e-16 "signed volume" volume t.volume;
  near ~eps:1e-16 "carried momentum" (volume *. speed) t.tangent;
  near "carried dye" (2. *. volume *. fields.(5+t.slab).(donor) /. (h *. area)) t.mg

let joint take =
  let arrays n = Array.init n (fun _ -> take size) in
  let rates = take size in
  let mixing i j = rates.(j*nx+i) in
  let fields = ref (arrays 7) in
  let pool = B.make ~nx ~ny ~dx ~layers:2 (column !fields) in
  let longer = B.copy pool in
  compare pool !fields;
  for _ = 1 to ticks do
    let wall = take 3 in
    let faces = arrays 4 in
    let count = ref 0 in
    let observe t = incr count; transfer !fields faces t in
    let step = B.step ~mixing ~observe ~limit:dt pool in
    assert (step.dt = dt && !count = 2*((nx-1)*ny + nx*(ny-1)));
    near "x wall impulse" wall.(0) step.wall_x;
    near "y wall impulse" wall.(1) step.wall_y;
    near "wall moment" wall.(2) step.wall_moment;
    fields := arrays 7;
    compare pool !fields
  done;
  let ordinary = (take 1).(0) and corner = (B.cell pool 0 0).h in
  assert (abs_float (ordinary -. corner) > 1e-4);
  let count = int_of_float (take 1).(0) in
  assert (count > 1);
  let remaining = ref (1. /. 120.) in
  Array.iter (fun expected ->
    let r = B.step ~mixing ~limit:!remaining longer in
    near ~eps:1e-16 "accepted duration" expected r.dt;
    remaining := !remaining -. r.dt
  ) (take count);
  assert (!remaining = 0.);
  compare longer (arrays 7);
  Printf.printf "Corner depth after %d steps, Basin and JointSlabs %.9f m, ordinary Pool %.9f m.\n"
    ticks corner ordinary;
  mixing

(* Embed strip.js down a single column. Reflections in x cancel
   locally. The y walls stay out of reach of the central collision. *)
let strip take =
  let modes = take 6 in
  let n = 8 and middle = ticks + 2 in
  let c = Column.make n in
  let profile i = Column.prepare c [1,modes.(i); 3,modes.(i+1); 5,modes.(i+2)] in
  let seed _ j =
    let v = if j = middle-1 then profile 0 else if j = middle+1 then profile 3
      else Array.make n 0. in
    B.{h = 1.12; u = Array.make n 0.; v; dye = Array.make n 0.}
  in
  List.iter (fun refit ->
    let pool = B.make ~nx:1 ~ny:(2*middle+1) ~dx ~layers:n seed in
    Array.iter (fun expected ->
      let step = B.step ~limit:dt ~refit pool in
      assert (step.dt = dt);
      let centre = B.cell pool 0 middle in
      near "strip momentum after mixing" expected (centre.h *. fst (Column.moments c centre.v))
    ) (take ticks)
  ) [false;true]

(* The two halves rotate in opposite directions. Give every grid
   exactly the same piecewise constant profile, with the wear on
   the same tile. As a separate preparation, fit the first and third
   cosines through those halves before the first water step. *)
let rotation ~mixing ~sign ~layers ~fit =
  let column = Column.make layers in
  let profile w =
    let a = Array.init layers (fun j -> if j < layers/2 then w else -.w) in
    if fit then ignore (Column.refit column a);
    let mean, contrast = Column.moments column a in
    near "initial mean" 0. mean;
    near "initial half difference" w contrast;
    a
  in
  let init i j =
    let x = (float i +. 0.5) *. dx -. 5. and y = (float j +. 0.5) *. dx -. 2.5 in
    let r = hypot x y in
    let w = 0.25 *. sign *. (if r <= 2. then 1. else if r >= 2.4 then 0.
      else cos (Float.pi *. (r -. 2.) /. 0.8) ** 2.) in
    B.{ h = 1.; u = profile (-.w *. y); v = profile (w *. x); dye = Array.make layers 0. }
  in
  let pool = B.make ~nx ~ny ~dx ~layers init in
  let limit = 1. /. 240. in
  for _ = 1 to 60 do
    let report = B.step ~mixing ~limit pool in
    assert (report.dt = limit)
  done;
  near ~eps:2e-10 "sealed volume" 50. (B.inventory pool).volume;
  let probe drive = Rotor.couple (B.copy pool) ~contact:Halves ~dt:(1. /. 120.) drive in
  let free = probe (Free 0.) and powered = probe (Driven (Float.pi /. 3.)) in
  [|free.omega; free.water_work; powered.shaft_work; powered.water_work|]

let contacts take mixing =
  let show sign name a =
    Printf.printf "%+.0f  %-14s  %+.9f  %+.9f  %+.9f  %+.9f\n%!"
      sign name a.(0) a.(1) a.(2) a.(3);
    assert (sign *. a.(0) > 0. && a.(1) < 0. && a.(2) > 0. && sign *. a.(3) > 0.)
  in
  print_endline "After 0.25 s, 192 x 96 at 240 Hz. One fresh contact at 120 Hz.";
  print_endline "    Pool               Free speed   Free water    Shaft work    Driven water";
  List.iter (fun sign ->
    let read name = let a = take 4 in show sign name a; a in
    let ordinary = read "Ordinary" in
    let _ = read "FittedPool" in
    let js = read "JointSlabs" in
    let run layers fit =
      let a = rotation ~mixing ~sign ~layers ~fit in
      let name = Printf.sprintf "Basin %d%s" layers (if fit then " fit" else "") in
      show sign name a;
      if layers = 2 then Array.iter2 (near "JointSlabs contact") js a;
      abs_float a.(0)
    in
    ignore (run 2 false);
    if Array.mem "--layers" Sys.argv then begin
      List.iter (fun n ->
        let slabs = run n false in
        let fitted = run n true in
        if n = 8 then assert (slabs < abs_float ordinary.(0) && abs_float ordinary.(0) < fitted)
      ) [4;8;16]
    end
  ) [1.;-1.]

let () =
  let take, finish = reference () in
  let header = take 5 in
  assert (header = [|float nx; float ny; dx; dt; float ticks|]);
  let mixing = joint take in
  strip take;
  contacts take mixing;
  finish ()
