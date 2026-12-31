module T = Torque.Double

type contact = Halves | Cosine
type t = {
  n : int;
  basis : float array array;
  first : float array;
  third : float array;
  halves : float array;
  cosine : float array;
}

let tilt = sqrt 2. -. 1.
let count c = c.n

let average n k j =
  let dz = Float.pi /. (2. *. float n) in
  T.mode_average sin (float k) (float j *. dz) (float (j+1) *. dz)

let make n =
  if n < 2 || n mod 2 <> 0 then invalid_arg "Column needs an even number of slabs";
  let dz = Float.pi /. (2. *. float n) in
  let first = Array.init n (average n 1) in
  let basis = Array.init n (fun k -> Array.init n (fun j ->
    cos (float (2*k+1) *. (float j +. 0.5) *. dz))) in
  { n; basis; first; third = Array.init n (average n 3);
    halves = Array.init n (fun j -> if j < n/2 then 1. +. tilt else 1. -. tilt);
    cosine = Array.map (fun x -> Float.pi /. 2. *. x) first }

let check c u =
  if Array.length u <> c.n || not (Array.for_all Float.is_finite u) then
    invalid_arg "Expected one finite velocity per slab"

let prepare c modes =
  let u = Array.make c.n 0. in
  List.iter (fun (k,a) ->
    if k <= 0 || k mod 2 = 0 || not (Float.is_finite a) then
      invalid_arg "Expected a positive odd frequency and finite amplitude";
    for j = 0 to c.n - 1 do
      u.(j) <- u.(j) +. a *. average c.n k j
    done) modes;
  check c u;
  u

let moments c u =
  check c u;
  let top = ref 0. and bottom = ref 0. in
  for j = 0 to c.n/2 - 1 do
    top := !top +. u.(j);
    bottom := !bottom +. u.(j + c.n/2)
  done;
  (!top +. !bottom) /. float c.n, (!top -. !bottom) /. float c.n

let dot a b =
  let s = ref 0. in
  for j = 0 to Array.length a - 1 do s := !s +. a.(j) *. b.(j) done;
  !s

let energy c u =
  check c u;
  0.5 *. dot u u /. float c.n

(* Each mode's slab averages are its midpoint samples times a common
   factor. The forward and backward transforms cancel that factor. *)
let damp c ~time u =
  check c u;
  if time < 0. || not (Float.is_finite time) then invalid_arg "Invalid damping time";
  if time > 0. then begin
    let modes = Array.mapi (fun k basis ->
      let w = float (2*k+1) in
      2. /. float c.n *. dot basis u *. exp (-.w *. w *. time)) c.basis in
    (* The midpoint cosine matrix is symmetric. *)
    for j = 0 to c.n - 1 do u.(j) <- dot c.basis.(j) modes done
  end

(* Both components of this column have the same clock. Share only
   the decay factor. Each transform keeps damp's dot and product order. *)
let damp_pair c ~time u v =
  check c u;
  check c v;
  if u == v then invalid_arg "Expected separate velocity components";
  if time < 0. || not (Float.is_finite time) then invalid_arg "Invalid damping time";
  if time > 0. then begin
    let x = Array.make c.n 0. and y = Array.make c.n 0. in
    for k = 0 to c.n - 1 do
      let basis = c.basis.(k) and w = float (2*k+1) in
      let decay = exp (-.w *. w *. time) in
      x.(k) <- 2. /. float c.n *. dot basis u *. decay;
      y.(k) <- 2. /. float c.n *. dot basis v *. decay
    done;
    for j = 0 to c.n - 1 do
      u.(j) <- dot c.basis.(j) x;
      v.(j) <- dot c.basis.(j) y
    done
  end

let refit c u =
  let m,s = moments c u in
  if c.n = 2 then 0. else
  let a,b = T.amplitudes Float.pi (sqrt 2.) m s in
  let old = energy c u in
  for j = 0 to c.n - 1 do
    u.(j) <- a *. c.first.(j) +. b *. c.third.(j)
  done;
  energy c u -. old

let weights c = function Halves -> c.halves | Cosine -> c.cosine

let read c contact u =
  match contact with
  | Halves ->
      let m,s = moments c u in
      T.blend tilt m s
  | Cosine ->
      check c u;
      dot c.cosine u /. float c.n

let norm c contact =
  let a = weights c contact in
  dot a a /. float c.n

let push c contact ~change u =
  if not (Float.is_finite change) then invalid_arg "Invalid velocity change";
  let before = read c contact u and w = weights c contact in
  for j = 0 to c.n - 1 do u.(j) <- u.(j) +. w.(j) *. change done;
  change *. (before +. 0.5 *. norm c contact *. change)
