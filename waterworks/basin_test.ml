open Waterworks
open Basin

let near a b =
  if not (abs_float (a -. b) < 2e-12) then
    failwith (Printf.sprintf "Basin: %.16g differs from %.16g" a b)

let no_mix _ _ = 0.
let sum = Array.fold_left (+.) 0.

(* One interior face. Slabs send in opposite directions or stand
   still. Different transverse speeds and dye loads identify the donor.
   The reading must include the face width, duration and slab share. *)
let () =
  let h = 1.25 and dx = 0.375 and dt = 0.003 in
  let u = [| 0.8; -0.3; 0.; 0.2 |] in
  let p = make ~nx:2 ~ny:1 ~dx ~layers:4 (fun i _ ->
    { h; u; v = Array.make 4 (float i -. 0.75);
      dye = Array.make 4 (float i +. 2.) }) in
  let seen = Array.make 4 false in
  let observe f =
    assert (f.x_face && f.i = 0 && f.j = 0 && not seen.(f.slab));
    seen.(f.slab) <- true;
    let speed = u.(f.slab) in
    let donor = if speed > 0. then 0. else 1. in
    let water = dt *. dx *. h *. speed /. 4. in
    near f.volume water;
    near f.tangent (water *. (donor -. 0.75));
    near f.mg (dt /. dx *. speed *. (donor +. 2.))
  in
  near (step ~mixing:no_mix ~observe ~limit:dt p).dt dt;
  assert (Array.for_all Fun.id seen)

let width = 4 and height = 3 and dx = 0.31
let area = dx *. dx

let cells f =
  for j = 0 to height-1 do
    for i = 0 to width-1 do f i j done
  done

(* Angular momentum carried by the cell-centre velocities about
   the upper left corner, in the coordinates of the wall report. *)
let moment p =
  let arm i = (float i +. 0.5) *. dx in
  let total = ref 0. in
  cells (fun i j ->
    let c = cell p i j in
    total := !total +. area *. c.h *. (arm i *. sum c.v -. arm j *. sum c.u));
  !total /. float (Column.count (column p))

let check n =
  let init i j =
    let h = 0.8 +. 0.04 *. float (i*i+j) in
    let u = Array.init n (fun s -> 0.29 *. float (i+s-3)) in
    let v = Array.init n (fun s -> 0.19 *. float (j-s+1)) in
    let dye = Array.init n (fun s -> if (i+2*j+s) mod 3 = 0 then 1. else 0.) in
    { h; u; v; dye }
  in
  let p = make ~nx:width ~ny:height ~dx ~layers:n init in
  let bound component =
    let speed = ref 0. in
    cells (fun i j ->
      let c = cell p i j in
      Array.iter (fun u -> speed := max !speed (abs_float u +. sqrt (9.81 *. c.h)))
        (component c));
    !speed
  in
  let clock = 0.76 *. dx /. (bound (fun c -> c.u) +. bound (fun c -> c.v)) in
  let swap = make ~nx:height ~ny:width ~dx ~layers:n (fun j i ->
    let c = init i j in { c with u = c.v; v = c.u }) in
  let uniform = copy p in
  let amount h = 7. *. area *. h /. float n in
  cells (fun i j ->
    let c = cell uniform i j in Array.fill c.dye 0 n (amount c.h));
  let before = inventory p and spin = moment p in
  let water = Array.make_matrix height width 0. and dye = Array.make_matrix height width 0. in
  let spent = Array.init height (fun _ -> Array.make_matrix width n 0.) in
  let turn = ref 0. in
  let observe f =
    let i,j = f.i,f.j in
    let a,b = if f.x_face then i+1,j else i,j+1 in
    let book account change =
      account.(j).(i) <- account.(j).(i) -. change;
      account.(b).(a) <- account.(b).(a) +. change
    in
    book water f.volume;
    book dye f.mg;
    let out = if f.volume > 0. then spent.(j).(i) else spent.(b).(a) in
    out.(f.slab) <- out.(f.slab) +. abs_float f.volume;
    turn := !turn +. (if f.x_face then f.tangent else -.f.tangent)
  in
  let advance = step ~mixing:no_mix ~limit:1. in
  let r = advance ~observe p in
  let t = advance swap in
  let u = advance uniform in
  near r.dt clock;
  near t.dt r.dt;
  near t.wall_x r.wall_y;
  near t.wall_y r.wall_x;
  near t.wall_moment (-.r.wall_moment);
  near u.dt r.dt;
  let after = inventory p in
  near after.mg before.mg;
  near after.volume before.volume;
  near (after.px -. before.px) r.wall_x;
  near (after.py -. before.py) r.wall_y;
  (* Start again from the same release. Charge damping only after the
     remap and refit only after damping. Neither should move dye. *)
  let mixed = make ~nx:width ~ny:height ~dx ~layers:n init in
  let fitted = copy mixed in
  let a = step ~limit:1. mixed in
  let b = step ~refit:true ~limit:1. fitted in
  let mid = inventory mixed in
  near (mid.kinetic -. after.kinetic) a.mix_energy;
  near b.mix_energy a.mix_energy;
  near ((inventory fitted).kinetic -. mid.kinetic) b.refit_energy;
  (* Each internal transverse impulse acts across one cell spacing.
     Opposite faces need not carry equal total transverse impulse. *)
  near (moment p -. spin) (r.wall_moment +. dx *. !turn);
  cells (fun i j ->
    let old = init i j and c = cell p i j and d = cell swap j i in
    near (area *. (c.h -. old.h)) water.(j).(i);
    near (sum c.dye -. sum old.dye) dye.(j).(i);
    Array.iter (fun v -> assert (v <= 0.76 *. old.h *. area /. float n +. 1e-14))
      spent.(j).(i);
    near c.h d.h;
    Array.iter2 near c.u d.v;
    Array.iter2 near c.v d.u;
    Array.iter2 near c.dye d.dye;
    assert (c.dye = (cell mixed i j).dye && c.dye = (cell fitted i j).dye);
    let plain = cell uniform i j in
    assert (plain.h = c.h && plain.u = c.u && plain.v = c.v);
    Array.iter (near (amount c.h)) plain.dye)

let () = List.iter check [2;4;8]

let rejects f = match f () with
  | exception Invalid_argument _ -> ()
  | _ -> failwith "Basin accepted invalid input"

let () =
  let single h = make ~nx:1 ~ny:1 ~dx ~layers:2 (fun _ _ ->
    { h; u = [| 1.; -1. |]; v = [| 0.; 0. |]; dye = [| 0.; 1. |] }) in
  rejects (fun () -> single 0.);
  let p = single 1. in
  let before = inventory p in
  rejects (fun () -> step ~limit:nan p);
  rejects (fun () -> step ~mixing:(fun _ _ -> -1.) ~limit:0.01 p);
  assert (inventory p = before);
  (cell p 0 0).dye.(0) <- -1.;
  rejects (fun () -> step ~limit:0.01 p)

(* Every overlap comes from a particular provisional slab. Reconstruct
   each final recipient independently of the solver's accumulation. *)
let () =
  let n = 8 in
  let p = make ~nx:3 ~ny:2 ~dx ~layers:n (fun i j ->
    let f k = float (2*i+j+k) /. 12. in
    { h = 1.; u = Array.init n f; v = Array.init n (fun k -> -.f k);
      dye = Array.init n (fun k -> f (7-k)) }) in
  let plain = copy p in
  let amounts = Array.make (6*n) (0.,0.,0.,0.) in
  let overlap s =
    assert (s.thickness > 0. && s.donor >= 0 && s.donor < n);
    let k = (3*s.row+s.col)*n+s.recipient in
    let depth,x,y,mg = amounts.(k) in
    amounts.(k) <- (depth +. s.thickness, x +. s.thickness *. s.velocity_x,
                    y +. s.thickness *. s.velocity_y, mg +. s.dye_mg)
  in
  let advance = step ~mixing:no_mix ~limit:1. in
  List.iter (fun speed -> rejects (fun () -> advance ~speed p)) [4.; infinity; nan];
  assert (inventory plain = inventory p);
  let t = advance ~speed:5. ~overlap p in
  assert (t = advance ~speed:5. plain);
  near t.dt (0.76 *. dx /. 10.);
  Array.iteri (fun i (depth,x,y,mg) ->
    let c = cell p (i/n mod 3) (i/n/3) in
    assert (c = cell plain (i/n mod 3) (i/n/3));
    near depth (c.h /. float n);
    near x (depth *. c.u.(i mod n));
    near y (depth *. c.v.(i mod n));
    near mg c.dye.(i mod n)
  ) amounts

(* Still water a metre deep, with a single dose at the far left
   corner. Both outlets see the same column. Each discharges a
   depth e and subtracts e times the normal jet velocity. *)
let corner withdrawal layers =
  let nx = 3 and ny = 3 and dx = 1. and crest = 0.75 and limit = 1. /. 32. in
  let p = make ~nx ~ny ~layers ~dx (fun i j ->
    { h = 1.; u = Array.make layers 0.; v = Array.make layers 0.;
      dye = Array.init layers (fun k -> if i+j+k = 0 then 1. else 0.) }) in
  let faces = Array.make 12 false and lost = ref 0. and mg = ref 0. in
  let jet = sqrt (2. *. 9.81 *. (1. -. crest) /. 3.) in
  let e = limit *. (2. /. 3.) *. (1. -. crest) *. jet in
  let send s =
    let k = 3*s.side+s.lane in
    assert (not faces.(k));
    faces.(k) <- true;
    near s.volume_out e;
    near s.mg_out (if k = 0 || k = 9 then
      (match withdrawal with Surface -> min 0.5 (float layers *. e) | Upper -> 2. *. e)
      else 0.);
    lost := !lost +. s.volume_out;
    mg := !mg +. s.mg_out
  in
  let before = inventory p in
  rejects (fun () -> step ~limit ~crest:nan p);
  let r = step ~limit ~mixing:no_mix ~withdrawal ~crest ~send p in
  near r.dt limit;
  assert (Array.for_all Fun.id faces);
  let after = inventory p in
  near (after.mg +. !mg) before.mg;
  near (after.volume +. !lost) before.volume;
  let c = cell p 0 0 in
  near c.h (1. -. 2. *. e);
  List.iter (fun a ->
    let m,s = Column.moments (column p) a in
    near (m *. c.h) (e *. jet);
    near m s
  ) [c.u; c.v];
  c

let () =
  assert (corner Upper 2 = corner Surface 2);
  List.iter (fun n -> ignore (corner Upper n); ignore (corner Surface n)) [4;8;16;128]
