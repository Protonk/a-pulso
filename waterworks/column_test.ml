open Waterworks.Column

let pi = Float.pi
let tilt = sqrt 2. -. 1.
let hold = 0.09 *. 0.25
let near a b = assert (abs_float (a -. b) < 1e-12)

(* Integrate by symmetry around the midpoint, independently of the
   endpoint difference used in prepare. Include the highest retained mode. *)
let sinc x = sin x /. x
let average n k j =
  let half = float k *. pi /. (4. *. float n) in
  sinc half *. cos (float (2*j+1) *. half)

let () =
  List.iter (fun n ->
    let c = make n in
    assert (count c = n);
    for i = 0 to n-1 do
      let k = 2*i+1 in
      let u = prepare c [k, 1.] in
      Array.iteri (fun j a -> near a (average n k j)) u;
      let old = energy c u in
      damp c ~time:hold u;
      let decay = exp (-. float (k*k) *. hold) in
      Array.iteri (fun j a -> near a (decay *. average n k j)) u;
      near (energy c u) (old *. decay *. decay)
    done
  ) [2;4;6;8;16]

let current c k q =
  prepare c [k, float k *. q; k+2, float (k+2) *. q]

(* Four grids can agree for the same wrong reason. At every boundary
   on these grids, sin(63z) = -sin z. Only the finer grid resolves
   both preparations in its own basis. *)
let () =
  List.iter (fun n ->
    let c = make n in
    let fast = prepare c [63, 0.63] and slow = prepare c [1, -0.01] in
    if n < 32 then Array.iter2 near fast slow;
    List.iter (damp c ~time:hold) [fast;slow];
    let a = read c Halves fast and b = read c Halves slow in
    assert (b < -0.007);
    near a (if n < 32 then b else 0.)
  ) [2;4;8;16;32]

(* The opposite releases have the same zero quarters. After the hold
   the upper average is sqrt(2) times the full mean for the 7,9 pair. *)
let () =
  List.iter (fun n ->
    let c = make n in
    List.iter (fun q ->
      let u = current c 7 q in
      if n <= 4 then Array.iter (near 0.) u else assert (energy c u > 0.);
      near (read c Halves u) 0.;
      for _ = 1 to 30 do damp c ~time:(hold /. 30.) u done;
      let m,s = moments c u in
      let a = q *. (exp (-81. *. hold) -. exp (-49. *. hold)) in
      near m (if n <= 4 then 0. else 2. *. a /. pi);
      near s (tilt *. m);
      near (read c Halves u) ((1. +. tilt *. tilt) *. m);
      near (read c Cosine u) 0.;
      if n >= 6 then begin
        assert (q *. read c Halves u < 0.);
        (* One refit at the deadline creates a pure first cosine.
           It preserves the two moments but changes the smooth reading. *)
        let before = energy c u in
        let cost = refit c u in
        assert (cost < 0.);
        near (energy c u) (before +. cost);
        Array.iteri (fun j v -> near v (a *. average n 1 j)) u;
        let x,y = moments c u in
        near x m; near y s;
        let f = sinc (pi /. (4. *. float n)) in
        near (read c Cosine u) (a *. pi /. 4. *. f *. f);
        near (refit c u) 0.
      end
    ) [-0.05;0.05]
  ) [2;4;6;8;16]

(* Replacing 7,9 by 3,5 hides the initial halves but a four-slab
   column sees the motion. Even after damping both contacts cancel. *)
let () =
  let c = make 4 in
  let u = current c 3 0.05 in
  let m,s = moments c u in
  near m 0.; near s 0.;
  assert (energy c u > 0.);
  damp c ~time:hold u;
  let m,s = moments c u in
  near m (0.1 /. pi *. (exp (-25. *. hold) -. exp (-9. *. hold)));
  assert (m < 0. && m +. s > 0.);
  near (read c Halves u) 0.;
  near (read c Cosine u) 0.

(* A refit can also add energy even though it preserves both halves. *)
let () =
  let c = make 8 and u = Array.make 8 1. in
  let cost = refit c u in
  (* The two averaged cosine modes are orthogonal on this grid. *)
  let r = (2. -. sqrt 2.) /. 4. and x = pi /. 32. in
  let a = pi /. 2. *. (1. -. r) *. sinc x in
  let b = -. 3. *. pi /. 2. *. r *. sinc (3. *. x) in
  near cost ((a *. a +. b *. b) /. 4. -. 0.5);
  assert (cost > 0.);
  near (energy c u) (0.5 +. cost);
  near (read c Halves u) 1.;
  let v = [|1.;-2.|] in
  near (refit (make 2) v) 0.;
  assert (v = [|1.;-2.|])

(* Give both preparations the same positive mean impulse. Check the
   charge against the velocities of all slabs, including a braking push. *)
let () =
  let n = 8 and change = 0.005 in
  let c = make n in
  List.iter (fun contact ->
    let weight j = match contact with
      | Halves -> if j < n/2 then 1. +. tilt else 1. -. tilt
      | Cosine -> pi /. 2. *. average n 1 j
    in
    let square w = w *. w in
    let weights = Array.init n weight in
    near (norm c contact)
      (Array.fold_left (fun a w -> a +. square w) 0. weights /. float n);
    List.iter (fun q ->
      let u = current c 7 q in
      damp c ~time:hold u;
      let old = Array.copy u in
      let work = push c contact ~change u in
      Array.iteri (fun j v -> near v (old.(j) +. change *. weight j)) u;
      near (fst (moments c u) -. fst (moments c old)) change;
      near work (energy c u -. energy c old);
      if contact = Halves && q > 0. then assert (work < 0.)
      else assert (work > 0.)
    ) [-0.05;0.05]
  ) [Halves;Cosine]

let invalid f =
  match f () with exception Invalid_argument _ -> () | _ -> assert false

let same x y = assert (Int64.bits_of_float x = Int64.bits_of_float y)
let same_array = Array.iter2 same

(* Compare both signed zeros, subnormal inputs, and exponential tails
   on both sides of underflow, including the highest retained mode. *)
let () =
  let tiny = Int64.float_of_bits 1L in
  List.iter (fun n ->
    let c = make n and w = float (2*n-1) in
    let check_pair time u v =
      let x = Array.copy u and y = Array.copy v in
      damp c ~time x;
      damp c ~time y;
      damp_pair c ~time u v;
      same_array u x;
      same_array v y
    in
    List.iter (fun time ->
      let u = prepare c [1,0.75; 3,-0.625; 2*n-1,0.5] in
      let v = Array.init n (fun j -> (float j +. 0.125) /. float n -. 0.5) in
      check_pair time u v;
      check_pair time (Array.init n (fun j -> if j mod 2 = 0 then -0. else 0.))
        (Array.init n (fun j -> if j mod 2 = 0 then tiny else -.tiny))
    ) [0.; -0.; tiny; hold; 710. /. (w *. w); 750. /. (w *. w); 710.; 750.];
    let u = Array.make n 1. and v = Array.make n (-1.) in
    check_pair 710. u v;
    assert (Array.exists (fun x -> classify_float x = FP_subnormal) u)
  ) [2;4;6;8;16;32;128]

(* The two interior cells have identical incoming water on step one.
   Only (17,1) has worn glaze. Subsequent steps have different depths. *)
let () =
  let module B = Waterworks.Basin in
  let nx = 19 and ny = 3 and layers = 8 in
  let mixing i j =
    let rate = 0.09 *. 1.12 *. 1.12 in
    if i = 17 && j = 1 then 1.1 *. rate else rate
  in
  let ordinary = B.make ~nx ~ny ~layers ~dx:(10. /. 192.) (fun _ _ ->
    {h = 1.12; u = Array.init layers (fun j -> float (j-4) /. 8.);
     v = Array.init layers (fun j -> float (j+1) /. 16.); dye = Array.make layers 0.}) in
  let paired = B.copy ordinary in
  for k = 1 to 4 do
    let limit = 1. /. 480. and refit = k = 3 in
    let a = B.step ~limit ~mixing ~refit ordinary in
    let b = B.step ~limit ~mixing ~refit ~paired:true paired in
    same a.dt b.dt;
    same a.mix_energy b.mix_energy;
    same a.refit_energy b.refit_energy;
    for i = 0 to nx-1 do
      for j = 0 to ny-1 do
        let a = B.cell ordinary i j and b = B.cell paired i j in
        same a.h b.h;
        same_array a.u b.u;
        same_array a.v b.v;
        same_array a.dye b.dye
      done
    done;
    if k = 1 then assert ((B.cell paired 16 1).u <> (B.cell paired 17 1).u)
  done

let () =
  List.iter (fun n -> invalid (fun () -> make n)) [-2;0;1;3];
  let c = make 2 and u = [|1.;2.|] in
  List.iter (fun pair -> invalid (fun () -> prepare c [pair]))
    [0,1.; -1,1.; 2,1.; 1,nan];
  invalid (fun () -> refit c [|1.|]);
  invalid (fun () -> read c Cosine [|0.;infinity|]);
  invalid (fun () -> push c Halves ~change:nan u);
  List.iter (fun time ->
    invalid (fun () -> damp c ~time u);
    invalid (fun () -> damp_pair c ~time u (Array.copy u))
  ) [-1.;nan;infinity];
  invalid (fun () -> damp_pair c ~time:hold u u);
  invalid (fun () -> damp_pair c ~time:hold u [|nan;1.|]);
  invalid (fun () -> damp_pair c ~time:hold [|1.|] u);
  damp c ~time:0. u;
  assert (u = [|1.;2.|])
