open Waterworks
open Rotor

let near x y = assert (abs_float (x -. y) < 1e-11)
let dt = 1. /. 120.
let speed = Float.pi /. 3.

(* Each slab rotates at its own prescribed rate about the axle. *)
let release ?(h=1.) nx rates =
  let layers = Array.length rates and dx = 10. /. float nx in
  Basin.make ~nx ~ny:(nx/2) ~dx ~layers (fun i j ->
    let x = (float i +. 0.5) *. dx -. 5. and y = (float j +. 0.5) *. dx -. 2.5 in
    { h; u = Array.map (fun r -> -.y *. r) rates;
      v = Array.map (fun r -> x *. r) rates;
      dye = Array.init layers (fun k -> if i = 0 && j = 0 && k = 0 then 1. else 0.) })

let angular p =
  let dx = Basin.dx p and n = Column.count (Basin.column p) in
  let total = ref 0. in
  for j = 0 to Basin.ny p - 1 do
    for i = 0 to Basin.nx p - 1 do
      let c = Basin.cell p i j in
      let x = (float i +. 0.5) *. dx -. 5. and y = (float j +. 0.5) *. dx -. 2.5 in
      for k = 0 to n-1 do
        total := !total +. c.h *. (x *. c.v.(k) -. y *. c.u.(k))
      done
    done
  done;
  !total *. dx *. dx /. float n

let check ?(dt=dt) p contact drive =
  let before = Basin.inventory p and start = angular p in
  let r = couple p ~contact ~dt drive in
  let after = Basin.inventory p in
  near before.volume after.volume;
  near before.mg after.mg;
  near (after.kinetic -. before.kinetic) r.water_work;
  near (angular p -. start) r.angular_impulse;
  (match drive with
   | Free initial ->
       near r.shaft_work 0.;
       near r.angular_impulse (1.6 *. (initial -. r.omega));
       assert (r.water_work +. 0.8 *. (r.omega ** 2. -. initial ** 2.) < 1e-11)
   | Driven held ->
       near r.omega held;
       near r.shaft_work (held *. r.angular_impulse);
       assert (r.water_work <= r.shaft_work +. 1e-11));
  r

(* Even when the phase dwarfs a bead spacing, eight separate patches
   must act. With saturated gain each touched cell reaches the rigid
   contact velocity exactly once. *)
let () =
  let p = release ~h:1.12 48 (Array.make 8 0.) in
  let r = check ~dt:1e18 p Halves (Free 1.) in
  assert (r.water_work > 0.);
  let read = Column.read (Basin.column p) Halves in
  let centre i = (float i +. 0.5) *. Basin.dx p in
  for j = 0 to Basin.ny p - 1 do
    for i = 0 to Basin.nx p - 1 do
      let c = Basin.cell p i j in
      let u = read c.u and v = read c.v in
      if u <> 0. || v <> 0. then begin
        near u (r.omega *. (2.5 -. centre j));
        near v (r.omega *. (centre i -. 5.))
      end
    done
  done

(* Numerical control from site/freeboard/hoop.js, makeHoop at angle
   zero, Pool with h=1, zero mean and (sx,sy) = sign * (-y,x)/4.
   Couple once before any water step. Free from speed uses hoop.free(). *)
let () =
  let run sign drive = check (release 192 [|sign*.0.25; -.sign*.0.25|]) Halves drive in
  List.iter (fun sign ->
    let r = run sign (Free 0.) in
    near r.omega (sign *. 0.01057052863949025);
    near r.water_work (-0.0016849341779816716)
  ) [-1.;1.];
  near (run 1. (Free speed)).omega 0.9508701898046786;
  let a = run 1. (Driven speed) and b = run (-1.) (Driven speed) in
  near a.shaft_work 0.1797466084516866;
  near b.shaft_work 0.219196586589448;
  near a.water_work 0.024618198262968027;
  near b.water_work (-0.011498054467762949)

(* Both weights read the same piecewise constant halves. On finer
   layers their squared norms differ, changing the response to a drive. *)
let () =
  let trial n contact =
    let p = release 48 (Array.init n (fun k -> if k < n/2 then 0.25 else -0.25)) in
    let r = check p contact (Driven speed) in
    r.angular_impulse, Column.norm (Basin.column p) contact
  in
  let a,_ = trial 2 Halves and b,_ = trial 2 Cosine in
  let c,nc = trial 8 Halves and d,nd = trial 8 Cosine in
  near a b; near a c;
  assert (d < c);
  near (c *. nc) (d *. nd)

(* Wait on the seventh and ninth cosines, then give each contact
   the same column at each point. Only the half weights detect it. *)
let () =
  let column = Column.make 8 in
  let rates = Column.prepare column [7,0.35; 9,0.45] in
  Column.damp column ~time:0.0225 rates;
  let p = release 48 rates in
  let a = check (Basin.copy p) Halves (Free 0.) in
  let b = check p Cosine (Free 0.) in
  assert (a.omega < 0. && a.water_work < 0.);
  near b.omega 0.; near b.water_work 0.

let () =
  let reject p dt drive =
    match couple p ~contact:Halves ~dt drive with
    | exception Invalid_argument _ -> ()
    | _ -> assert false
  in
  let p = release 48 [|0.;0.|] in
  reject p 0. (Free 0.);
  reject p dt (Free nan);
  reject p dt (Driven 3.);
  reject (release 16 [|0.;0.|]) dt (Free 0.);
  near (check p Halves (Driven 0.)).angular_impulse 0.
