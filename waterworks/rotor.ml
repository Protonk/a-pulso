type drive = Free of float | Driven of float
type reading = {
  omega : float;
  water_work : float;
  shaft_work : float;
  angular_impulse : float;
}

let radius = 1.75 and width = 0.24 and beads = 8
let inertia = 1.6 and drag = 18.
let square x = x *. x

(* As in site/freeboard/hoop.js, place all eight bead centres at
   the midpoint predicted by the entering speed. The footprints
   are disjoint, so each wet cell contributes at most once. *)
let patches p phase visit =
  (* At a large phase, adding a bead spacing can round back to phase. *)
  let phase = mod_float phase (2. *. Float.pi) in
  let dx = Basin.dx p in
  let start x = int_of_float (floor ((x -. width) /. dx)) in
  let stop x = int_of_float (ceil ((x +. width) /. dx)) - 1 in
  let centre i = (float i +. 0.5) *. dx in
  for k = 0 to beads - 1 do
    let angle = phase +. float k *. 2. *. Float.pi /. float beads in
    let x = 5. +. radius *. cos angle and y = 2.5 +. radius *. sin angle in
    for j = start y to stop y do
      for i = start x to stop x do
        let a = centre i and b = centre j in
        let w = 1. -. (square (a -. x) +. square (b -. y)) /. square width in
        if w > 0. then visit (Basin.cell p i j) (2.5 -. b) (a -. 5.) w
      done
    done
  done

let couple p ~contact ~dt drive =
  let dx = Basin.dx p and column = Basin.column p in
  let initial = match drive with Free v | Driven v -> v in
  let phase = 0.5 *. initial *. dt in
  if abs_float (float (Basin.nx p) *. dx -. 10.) > 1e-12 ||
     abs_float (float (Basin.ny p) *. dx -. 5.) > 1e-12 || dx > width
  then invalid_arg "The hoop needs a 10 by 5 m basin with cells at most 0.24 m wide";
  if not (dt > 0. && Float.is_finite phase) then invalid_arg "Invalid hoop interval or speed";
  (match drive with
   | Driven v when abs_float v > 2. -> invalid_arg "Driven speed exceeds 2 rad/s"
   | _ -> ());
  let area = square dx and norm = Column.norm column contact in
  (* The water sees the same end speed at every patch. Solve for
     that speed before applying any velocity changes. *)
  let wet = ref [] and added = ref 0. and momentum = ref 0. in
  patches p phase (fun c tx ty w ->
    let gain = -.expm1 (-.drag *. dt *. w *. w) in
    let u = Column.read column contact c.u and v = Column.read column contact c.v in
    let mass = area *. c.h *. gain /. norm in
    added := !added +. mass *. (square tx +. square ty);
    momentum := !momentum +. mass *. (tx *. u +. ty *. v);
    wet := (c,tx,ty,gain,u,v) :: !wet);
  let omega = match drive with
    | Free v -> (inertia *. v +. !momentum) /. (inertia +. !added)
    | Driven v -> v
  in
  let turn = ref 0. and work = ref 0. in
  List.iter (fun ((c : Basin.cell),tx,ty,gain,u,v) ->
    let push t value velocity =
      let change = gain *. (t *. omega -. value) /. norm in
      turn := !turn +. t *. c.h *. change;
      work := !work +. c.h *. Column.push column contact ~change velocity
    in
    push tx u c.u;
    push ty v c.v
  ) (List.rev !wet);
  let angular_impulse = area *. !turn in
  let shaft_work = match drive with Free _ -> 0. | Driven _ -> omega *. angular_impulse in
  { omega; angular_impulse; shaft_work; water_work = area *. !work }
