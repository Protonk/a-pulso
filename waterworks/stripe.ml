type pattern = P | Q | R

(* Slot zero reaches the exit first. Each symmetric bump contributes
   one unit in each half of its slot, before applying the sign. *)
let signs = function
  | P -> [|1; 1; -1; 1; 1; 1; -1; 1; 1|]
  | Q -> [|1; -1; 1; 1; 1; 1; 1; -1; 1|]
  | R -> [|1; 1; 1; -1; 1; -1; 1; 1; 1|]

module Counts = Torque.Make (struct
  type t = int
  let two = 2
  let add = ( + )
  let sub = ( - )
  let mul = ( * )
  let div a b =
    if a mod b <> 0 then invalid_arg "Fractional half-strip count";
    a / b
  let positive x = x > 0
end)

type record = (int * int) list
type exact = { rows18 : int array; a72 : int }

let equal n =
  if n < 1 || 18 mod n <> 0 then invalid_arg "Choose a divisor of 18";
  List.init (n-1) (fun i -> (i+1) * 18 / n)

let capture ~cuts pattern =
  let slot = signs pattern in
  let parcel start stop =
    if start >= stop || stop > 18 then invalid_arg "Expected increasing interior cuts";
    let count = ref 0 in
    for i = start to stop - 1 do count := !count + slot.(i/2) done;
    stop, (stop, !count)
  in
  snd (List.fold_left_map parcel 0 (cuts @ [18]))

let totals record = List.map snd record

let translate record ~steps =
  if steps < 0 then invalid_arg "Negative travel";
  let whole = steps / 18 mod 8 and cut = steps mod 18 in
  if cut <> 0 && not (List.mem_assoc cut record) then None else
  let open Counts in
  let total = List.fold_left ( + ) 0 (totals record) in
  let sent = List.fold_left (fun a (stop, n) -> if stop <= cut then a+n else a) 0 record in
  let at j value = if j = whole then value else 0 in
  let rows18 = Array.init 8 (fun j ->
    stripe_row (at j total) (at j sent) (at ((j+7) mod 8) sent)) in
  let difference = stripe_crossed total sent in
  let a72 = stripe_reading difference 0 2 in
  Some { rows18; a72 = if whole mod 2 = 0 then a72 else -a72 }

type launch = Sine | Visible | Bumps of pattern
type rule = Keep | Rebuild | Half_rows
type flux = Upwind | Diffusive
type sample = { rows : float array; a : float }

open Torque.Double
let pi = Float.pi
let jump = function Upwind -> 1. | Diffusive -> 5.
let alternate j x = if j mod 2 = 0 then x else -. x
let initial = function
  | Sine -> 0., 12. /. (pi *. pi)
  | Visible -> 2. /. pi, 0.
  | Bumps _ -> 5. /. 72., 0.

let step hz ticks =
  if hz < 20 || ticks < 0 then invalid_arg "Expected at least 20 Hz and nonnegative ticks";
  0.2 /. float hz

(* The alternating average sees just one spatial mode. Its two real
   exponents at d=5 are both negative. Evaluate them separately. *)
let mode rule flux launch ~hz ~ticks =
  let dt = step hz ticks in
  let tau = float ticks *. dt in
  let d = jump flux and a,b = initial launch in
  let evolve t a b =
    let w = sqrt (abs_float (12. -. d *. d)) in
    let p = (d *. a +. 2. *. b) /. w in
    if d = 1. then exp (-.t) *. (a *. cos (w *. t) -. p *. sin (w *. t))
    else ((a -. p) *. exp ((w -. d) *. t) +. (a +. p) *. exp ((-.w -. d) *. t)) /. 2.
  in
  match rule with
  | Keep -> evolve tau a b
  | Rebuild ->
      if ticks = 0 then a else evolve dt a b *. evolve dt 1. 0. ** float (ticks-1)
  | Half_rows ->
      if launch <> Sine || flux <> Upwind then invalid_arg "Expected the upwind sine control";
      -.2. /. pi *. exp (-.tau) *. sin (3. *. tau)

(* A smooth bump primitive is only needed when a grid line cuts a
   half-strip. Keep endpoints integral until the final division. *)
let prefix slot n distance =
  let whole = 9 * distance / n and rem = 9 * distance mod n in
  let count = ref 0 in
  for i = 0 to whole - 1 do count := !count + slot.(i) done;
  if rem = 0 then float !count else
  let t = float rem /. float n in
  float !count +. float slot.(whole) /. (1. +. exp (1. /. t -. 1. /. (1. -. t)))

let means launch n =
  match launch with
  | Bumps p ->
      let cut = prefix (signs p) n in
      Array.init (8*n) (fun i ->
        if i >= n then 0. else float n *. (cut (n-i) -. cut (n-i-1)) /. 9.)
  | Sine | Visible ->
      let wave = if launch = Sine then sin else cos in
      let scale = 2. *. float n /. pi *. sin (pi /. (2. *. float n)) in
      Array.init (8*n) (fun i ->
        let y = (float (i mod n) +. 0.5) /. float n -. 0.5 in
        alternate (i/n) (scale *. wave (pi *. y)))

let observe n state =
  let rows = Array.init 8 (fun j ->
    let sum = ref 0. in
    for i = j*n to (j+1)*n - 1 do sum := !sum +. state.(i) done;
    !sum /. float n) in
  let parity i = rows.(i) +. rows.(i+2) +. rows.(i+4) +. rows.(i+6) in
  { rows; a = stripe_reading (parity 0) (parity 1) 8. }

let reference launch ~hz ~ticks =
  let dt = step hz ticks in
  match launch with
  | Sine | Visible ->
      (* A full wave passes every ten seconds. Reduce whole ticks
         before conversion, while the low bits are still available. *)
      let phase = if hz > max_int / 10 then ticks else ticks mod (10*hz) in
      let tau = dt *. float phase in
      let wave = if launch = Sine then -.sin (pi *. tau) else cos (pi *. tau) in
      observe 1 (Array.init 8 (fun j -> alternate j (2. /. pi *. wave)))
  | Bumps p ->
      if hz > max_int / 45 then invalid_arg "Clock exceeds integer cut resolution";
      let period = 5*hz in
      let j = ticks / period mod 8 and pos = ticks mod period in
      let cut = prefix (signs p) period in
      let sent = cut pos /. 9. in
      let rows = Array.make 8 0. in
      rows.(j) <- cut period /. 9. -. sent;
      rows.((j+1) mod 8) <- sent;
      observe 1 rows

(* Evolve all eight physical rows independently of the mode solution.
   The finer control stores only averages and uses central slopes even
   within a Runge-Kutta step. *)
let advance rule flux launch ~hz ~ticks =
  let n = if rule = Half_rows then 2 else 1 in
  let dt = step hz ticks *. float n and d = jump flux in
  let count = 8*n in
  let left i = (i + count - 1) mod count and right i = (i + 1) mod count in
  let central y i = stripe_slope y.(left i) y.(right i) in
  let a = means launch n in
  let state = if rule = Half_rows then a else
    Array.append a (Array.init count (fun i -> alternate i (snd (initial launch)))) in
  let rate y =
    let b i = if rule = Half_rows then central y i else y.(count+i) in
    let faces = Array.init count (fun i ->
      let j = right i in
      stripe_flux d (y.(i) +. b i) (y.(j) -. b j)) in
    let change = Array.make (Array.length y) 0. in
    for i = 0 to count - 1 do
      let da,db = stripe_rates y.(i) faces.(left i) faces.(i) in
      change.(i) <- da;
      if rule <> Half_rows then change.(count+i) <- db
    done;
    change
  in
  let stage weight k = rate (Array.mapi (fun i x -> x +. weight *. k.(i)) state) in
  for _ = 1 to ticks do
    let k1 = rate state in
    let k2 = stage (dt /. 2.) k1 in
    let k3 = stage (dt /. 2.) k2 in
    let k4 = stage dt k3 in
    Array.iteri (fun i x ->
      state.(i) <- x +. dt /. 6. *. (k1.(i) +. 2. *. (k2.(i) +. k3.(i)) +. k4.(i))
    ) state;
    if rule = Rebuild then
      for i = 0 to count - 1 do state.(count+i) <- central state i done
  done;
  observe n state

(* At constant depth and through-speed, the periodic depth and normal
   fluxes cancel pairwise. Transport physical tangential momentum using
   the two identical half-column donors. *)
let donor ~divisions launch ~hz ~ticks =
  let n = divisions and h = 0.102 and u = 0.05 and v = 0.2 in
  let ratio = float n /. float hz and speed = v +. sqrt (9.81 *. h) in
  ignore (step hz ticks);
  if n < 1 || n > Sys.max_array_length / 8 || ratio *. speed > 0.76 then
    invalid_arg "Choose a positive subdivision and a stable water clock";
  let mass = mass_flux (h *. v) (h *. v) speed h h in
  let m = Array.map (fun a -> h *. (u *. a)) (means launch n) in
  let faces = Array.make (8*n) 0. in
  for _ = 1 to ticks do
    for i = 0 to 8*n - 1 do
      let half = tangent_flux mass h h m.(i) m.((i+1) mod (8*n)) in
      faces.(i) <- half +. half
    done;
    for i = 0 to 8*n - 1 do
      m.(i) <- transport m.(i) ratio faces.((i+8*n-1) mod (8*n)) faces.(i)
    done
  done;
  observe n (Array.map (fun value -> value /. h /. u) m)
