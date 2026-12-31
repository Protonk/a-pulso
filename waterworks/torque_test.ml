open Waterworks.Torque.Double

let sum n f =
  let s = ref 0. in
  for i = 0 to n - 1 do s := !s +. f i done;
  !s

(* Compare cell impulses about a shifted origin with the independent
   sum of internal face transfers, then with the boundary formula.
   The small dyadic inputs and all intermediate values are exact. *)
let grid width height q =
  let measure x y =
    let cells = sum height (fun j -> sum width (fun i ->
      turn (float i -. 1.5) (float j +. 2.5)
        (x i j) (x (i+1) j) (y i j) (y i (j+1)))) in
    let offsets = sum height (fun j -> sum width (fun i ->
      edge (x i j) (x (i+1) j) (y i j) (y i (j+1)))) in
    let across = sum height (fun j -> sum (width-1) (fun i -> x (i+1) j)) in
    let down = sum width (fun i -> sum (height-1) (fun j -> y i (j+1))) in
    assert (cells = across -. down);
    assert (cells +. offsets = 0.);
    cells
  in
  let column i = sum height (q i) in
  let row j = sum width (fun i -> q i j) in
  let x i j =
    if i = 0 || i = width then 0. else middle (q (i-1) j) (q i j)
  and y i j =
    if j = 0 || j = height then 0. else middle (q i (j-1)) (q i j)
  in
  let direct = measure x y in
  assert (direct = edge (column 0) (column (width-1)) (row 0) (row (height-1)));
  let vertex i j =
    if i = 0 || i = width || j = 0 || j = height then 0.
    else corner (q (i-1) (j-1)) (q i (j-1)) (q (i-1) j) (q i j)
  in
  let x i j = middle (vertex i j) (vertex i (j+1))
  and y i j = middle (vertex i j) (vertex (i+1) j) in
  assert (measure x y = 0.);
  direct

let () =
  for width = 1 to 3 do
    for height = 1 to 3 do
      for mask = 0 to (1 lsl (width * height)) - 1 do
        let q i j = if mask land (1 lsl (j * width + i)) = 0 then -1. else 1. in
        ignore (grid width height q)
      done
    done
  done;
  let pulse a b i j = if (i,j) = (a,b) then 1. else 0. in
  assert (grid 3 3 (pulse 0 1) = -0.5);
  assert (grid 3 3 (pulse 0 0) = 0.)

(* Equal halves, unit depth. Permit any tangential velocity between
   neighbours. tangent_flux gives the contribution of one half. *)
let face a b left right =
  let q = mass_flux a b 6. 1. 1. in
  let donor = 2. *. tangent_flux q 1. 1. left right in
  let lo = min (q *. left) (q *. right)
  and hi = max (q *. left) (q *. right) in
  assert (lo <= donor && donor <= hi);
  q, donor, lo, hi

let () =
  (* A parallel shear can use zero throughout. With both velocity
     components (2,0;0,2), the common corner gives 1 on all four
     faces. That value is admissible, although neither donor sends it. *)
  assert (face 1. 1. 0. 0. = (1.,0.,0.,0.));
  assert (face 0. 0. 1. (-1.) = (0.,0.,0.,0.));
  let t = middle 0. (corner 4. 0. 0. 4.) in
  assert (t = 1. && twist t t t t = 0.);
  assert (face 2. 0. 2. 0. = (1.,2.,0.,2.));
  assert (face 0. 2. 0. 2. = (1.,0.,0.,2.));
  assert (face (-2.) 0. 2. 0. = (-1.,0.,-2.,0.))

(* Energy of the isolated tangential transfer only. Check it by
   expanding the change into initial work and a quadratic remainder. *)
let gain q left right f =
  let t = 1. /. 16. in
  let work = (right -. left) *. (f -. q *. (right +. left) /. 2.) in
  let square v = (f -. q *. v) *. (f -. q *. v) in
  let rem = square left /. (1. -. t *. q) +. square right /. (1. +. t *. q) in
  let value = cost t q left right f in
  assert (abs_float (value -. t *. work -. t *. t *. rem /. 2.) < 1e-15);
  value

(* Cross-check the same generated formula with small fractions.
   Unreduced products suffice for these fixed inputs. *)
let () =
  let module Exact = Waterworks.Torque.Make (struct
    type t = int * int
    let two = 2,1
    let add (a,b) (c,d) = a*d + b*c, b*d
    let sub (a,b) (c,d) = a*d - b*c, b*d
    let mul (a,b) (c,d) = a*c, b*d
    let div (a,b) (c,d) = assert (c <> 0); a*d, b*c
    let positive (a,b) = a*b > 0
  end) in
  List.iter (fun q ->
    let v = q,1 in
    let check t f k =
      let a,b = Exact.cost t v v v f in
      assert (k*a = b)
    in
    check (1,16) (1,2) 1020;
    check (1,3) (2,3) 72
  ) [-1;1]

let () =
  (* Both rows have (u,v) = (s,s) on the left and (-s,-s) on
     the right. The admissible intervals collapse to singletons. *)
  List.iter (fun s ->
    assert (face s (-.s) s (-.s) = (0.,0.,0.,0.));
    List.iter (fun q ->
      assert (face q q q q = (q,1.,1.,1.));
      assert (gain q q q 1. = 0.);
      assert (abs_float (gain q q q 0.5 -. 1. /. 1020.) < 1e-15)
    ) [s; -.s];
    assert (twist 0. 0. 1. 1. = -2.);
    (* The arithmetic product corner balances torque but violates
       both intervals. Preserving the y transfers instead forces the
       two x transfers to sum to 2. Check unequal splits too. *)
    let t = middle 0. (corner 1. 1. 1. 1.) in
    assert (t = 0.5 && twist t t t t = 0.);
    assert (gain 0. s (-.s) t = (1. -. 64. *. s) /. 1024.);
    List.iter (fun x0 ->
      let x1 = 2. -. x0 in
      assert (twist x0 x1 1. 1. = 0.);
      assert (power s (-.s) x0 x1 = -4. *. s);
      assert ((gain 0. s (-.s) x0 +. gain 0. s (-.s) x1 > 0.) = (s < 0.))
    ) [-1.; 0.; 1.; 1.5]
  ) [-1.; 1.]

(* Reverse only u. Can the four water transfers and the kinetic
   energy identify the turn? Test a decoder on this finite pair. *)
let () =
  let open Waterworks.Instrument in
  let sample name u =
    let q, x, _, _ = face u (-.u) 1. (-1.) in
    let l, y0, _, _ = face 1. 1. u u in
    let r, y1, _, _ = face (-1.) (-1.) (-.u) (-.u) in
    (name, (q,q,l,r,2. *. (u *. u +. 1.))), (name, twist x x y0 y1)
  in
  let histories = ["left"; "right"] in
  let readings, answers = List.split [sample "left" (-1.); sample "right" 1.] in
  let evidence = recover ~histories ~readings ~answers in
  assert (check ~histories ~readings ~answers evidence);
  assert (match evidence with Conflict _ -> true | Table _ -> false)

(* Simpson quadrature on [i,i+1] for a separate smooth control.
   Both signs have identical v and identical kinetic energy. The
   mean of u in x vanishes at every y, so its y moment also vanishes. *)
let integral i f =
  let n = 2048 in
  sum (n+1) (fun k ->
    let w = if k = 0 || k = n then 1. else if k mod 2 = 0 then 2. else 4. in
    w *. f (i +. float k /. float n)) /. (3. *. float n)

let () =
  let near a b = assert (abs_float (a -. b) < 1e-11) in
  let pi = Float.pi in
  let row y = sin (pi *. y /. 2.) in
  let v x y = 2. *. cos (pi *. x /. 2.) *. row y in
  (* Multiplying u by g preserves its zero x moments and its value
     on y = 1. Now even the cell mean of u v is zero. The integral
     separates into the transfer on y = 1 and this row factor. *)
  let g y = -. (1. +. 3. *. cos (pi *. y)) /. 2. in
  near (g 1.) 1.;
  List.iter (fun j ->
    near (integral j row) (2. /. pi);
    near (integral j (fun y -> g y *. row y)) 0.
  ) [0.;1.];
  List.iter (fun s ->
    let u x = s *. (sin (2. *. pi *. x) -. 2. *. sin (4. *. pi *. x)) in
    (* The client writes the release with a double-angle identity
       independently of the generated cosine-square expression. *)
    for i = 0 to 32 do
      for j = 0 to 32 do
        let x = float i /. 16. and y = float j /. 16. in
        let a,b = release Float.sin Float.cos pi s x y in
        near a (u x *. g y);
        near b (v x y)
      done
    done;
    let transfer i =
      near (u i) 0.;
      near (u (i +. 0.5)) 0.;
      near (integral i u) 0.;
      near (integral i (fun x -> (x -. i -. 0.5) *. u x)) 0.;
      integral i (fun x -> u x *. v x 1.)
    in
    near (u 2.) 0.;
    (* Across x = 1 the normal velocity vanishes. Integrating u v
       on y = 1 gives opposite resolved turns for the two signs. *)
    let left = transfer 0. and right = transfer 1. in
    let expected = -.s *. 32. /. (315. *. pi) in
    near (twist 0. 0. left right) expected;
    near (twist 0. 0. (g 1. *. left) (g 1. *. right)) expected
  ) [-1.; 1.]
