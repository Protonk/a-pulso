module T = Torque.Double

type withdrawal = Outlet.withdrawal = Surface | Upper
type spill = Outlet.spill = { side : int; lane : int; volume_out : float; mg_out : float }

type cell = { h : float; u : float array; v : float array; dye : float array }
type inventory = {
  volume : float; px : float; py : float; mg : float;
  kinetic : float; potential : float; min_depth : float
}
type transfer = {
  x_face : bool; i : int; j : int; slab : int;
  volume : float; tangent : float; mg : float
}
type slice = {
  col : int; row : int; donor : int; recipient : int;
  thickness : float; velocity_x : float; velocity_y : float; dye_mg : float
}
type report = {
  dt : float; wall_x : float; wall_y : float; wall_moment : float;
  mix_energy : float; refit_energy : float
}

let g = 9.81
let ordinary _ _ = 0.09 *. 1.12 *. 1.12
let positive x = x > 0. && Float.is_finite x
let nonnegative x = x >= 0. && Float.is_finite x

(* Each face writes equal and opposite rates to its neighbours. Keep
   outgoing donor fractions separate from incoming dye until all four
   faces have acted. Reuse the buffers for provisional layers. *)
type changes = {
  mass : float array; fx : float array; fy : float array;
  spent : float array; incoming : float array
}
type t = {
  nx : int; ny : int; dx : float; column : Column.t;
  mutable cells : cell array; mutable next : cell array;
  sx : float array; sy : float array; change : changes
}

let nx p = p.nx
let ny p = p.ny
let dx p = p.dx
let column p = p.column
let cell p i j =
  if i < 0 || i >= p.nx || j < 0 || j >= p.ny then invalid_arg "Outside the basin";
  p.cells.(j*p.nx+i)

let check c =
  if not (positive c.h && Array.for_all Float.is_finite c.u &&
          Array.for_all Float.is_finite c.v && Array.for_all nonnegative c.dye)
  then invalid_arg "Expected positive depth, finite velocities and nonnegative dye"

let make ~nx ~ny ~dx ~layers init =
  if nx < 1 || ny < 1 || layers < 2 || nx > Sys.max_array_length / ny / layers
     || not (positive dx && positive (dx *. dx)) then invalid_arg "Invalid basin dimensions";
  let column = Column.make layers and count = nx*ny in
  let cells = Array.init count (fun k ->
    let c = init (k mod nx) (k / nx) in
    if Array.length c.u <> layers || Array.length c.v <> layers ||
       Array.length c.dye <> layers then invalid_arg "Wrong number of slabs";
    check c;
    { h = c.h; u = Array.copy c.u; v = Array.copy c.v; dye = Array.copy c.dye }) in
  let slab () = Array.make layers 0. and rates () = Array.make (layers * count) 0. in
  let next = Array.init count (fun _ -> { h = 0.; u = slab (); v = slab (); dye = slab () }) in
  let change = { mass = rates (); fx = rates (); fy = rates ();
                 spent = rates (); incoming = rates () } in
  { nx; ny; dx; column; cells; next; change; sx = Array.make count 0.; sy = Array.make count 0. }

let copy p =
  make ~nx:p.nx ~ny:p.ny ~dx:p.dx ~layers:(Column.count p.column) (cell p)

let energy column c = Column.energy column c.u +. Column.energy column c.v

let inventory p =
  let volume = ref 0. and mg = ref 0. and low = ref infinity in
  let px = ref 0. and py = ref 0. and kinetic = ref 0. and potential = ref 0. in
  let area = p.dx *. p.dx in
  Array.iter (fun c ->
    check c;
    let water = c.h *. area in
    volume := !volume +. water;
    low := min !low c.h;
    px := !px +. water *. fst (Column.moments p.column c.u);
    py := !py +. water *. fst (Column.moments p.column c.v);
    kinetic := !kinetic +. water *. energy p.column c;
    potential := !potential +. 0.5 *. g *. c.h *. water;
    mg := Array.fold_left (+.) !mg c.dye
  ) p.cells;
  { volume = !volume; px = !px; py = !py; mg = !mg; min_depth = !low;
    kinetic = !kinetic; potential = !potential }

(* All layers share one speed bound per direction on a face. *)
let interval p limit speed =
  if not (positive limit) then invalid_arg "Expected a positive time limit";
  let x = ref 0. and y = ref 0. in
  let peak a = Array.fold_left (fun m u -> max m (abs_float u)) 0. a in
  Array.iteri (fun k c ->
    check c;
    let wave = sqrt (g *. c.h) in
    p.sx.(k) <- peak c.u +. wave;
    p.sy.(k) <- peak c.v +. wave;
    x := max !x p.sx.(k);
    y := max !y p.sy.(k)
  ) p.cells;
  let bound = match speed with
    | None -> !x +. !y
    | Some a ->
        if not (positive a && a >= !x && a >= !y) then
          invalid_arg "Prescribed face speed does not bound the water";
        Array.fill p.sx 0 (Array.length p.sx) a;
        Array.fill p.sy 0 (Array.length p.sy) a;
        a +. a
  in
  let dt = min limit (0.76 *. p.dx /. bound) in
  if not (positive dt) then invalid_arg "Basin clock cannot advance";
  dt

(* As in the strip, each slab uses n times its physical depth, so h*u
   is the momentum passed to the flux formulas. Divide by n to report
   the integrated amounts. Dye already records the mass in one slab. *)
let collect p dt observe x_face =
  let n = Column.count p.column and d = p.change in
  let lines, length, base, stride, speeds, normal, tangent =
    if x_face then p.ny, p.nx, p.nx, 1, p.sx, d.fx, d.fy
    else p.nx, p.ny, 1, p.nx, p.sy, d.fy, d.fx in
  let ratio = dt /. p.dx and scale = dt *. p.dx /. float n in
  let impulse = ref 0. and moment = ref 0. in
  let wall k sign =
    let c = p.cells.(k) in
    let u = if x_face then c.u else c.v in
    let force = ref 0. in
    for s = 0 to n-1 do
      let m = c.h *. u.(s) in
      let stress = m *. u.(s) and right = sign *. m in
      let f = sign *. T.normal_flux g speeds.(k) c.h c.h (-.right) right stress stress in
      normal.(n*k+s) <- normal.(n*k+s) +. f;
      force := !force +. f
    done;
    !force
  in
  for line = 0 to lines-1 do
    let first = wall (base*line) 1. in
    for a = 0 to length-2 do
      let k = base*line + stride*a in
      let l = p.cells.(k) and r = p.cells.(k+stride) in
      let speed = max speeds.(k) speeds.(k+stride) in
      let u = if x_face then l.u else l.v and v = if x_face then l.v else l.u in
      let w = if x_face then r.u else r.v and z = if x_face then r.v else r.u in
      for s = 0 to n-1 do
        let i = n*k+s and j = n*(k+stride)+s in
        let m = l.h *. u.(s) and b = r.h *. w.(s) in
        let q = T.mass_flux m b speed l.h r.h in
        let f = T.normal_flux g speed l.h r.h m b (m *. u.(s)) (b *. w.(s)) in
        let t = 2. *. T.tangent_flux q l.h r.h (l.h *. v.(s)) (r.h *. z.(s)) in
        d.mass.(i) <- d.mass.(i) -. q;
        d.mass.(j) <- d.mass.(j) +. q;
        normal.(i) <- normal.(i) -. f;
        normal.(j) <- normal.(j) +. f;
        tangent.(i) <- tangent.(i) -. t;
        tangent.(j) <- tangent.(j) +. t;
        let from = if q > 0. then i else j and dest = if q > 0. then j else i in
        let donor = if q > 0. then l else r in
        let fraction = ratio *. abs_float q /. donor.h in
        let mg = fraction *. donor.dye.(s) in
        d.spent.(from) <- d.spent.(from) +. fraction;
        d.incoming.(dest) <- d.incoming.(dest) +. mg;
        match observe with
        | None -> ()
        | Some emit ->
            emit { x_face; i = k mod p.nx; j = k / p.nx; slab = s;
                   volume = scale *. q; tangent = scale *. t;
                   mg = if q > 0. then mg else -.mg }
      done
    done;
    let last = wall (base*line + stride*(length-1)) (-1.) in
    let change = scale *. (first +. last) in
    let arm = (float line +. 0.5) *. p.dx *. (if x_face then -1. else 1.) in
    impulse := !impulse +. change;
    moment := !moment +. arm *. change
  done;
  !impulse, !moment

(* Combine both axes before changing the vertical boundaries. In the
   scratch arrays mass now marks each donor's lower edge and spent is
   its thickness. Move both velocity components and dye by overlap. *)
let remap p ratio overlap k =
  let src = p.cells.(k) and dst = p.next.(k) and d = p.change in
  let n = Column.count p.column in
  let first = n*k and total = ref 0. and equal = ref true in
  for s = 0 to n-1 do
    let i = first+s in
    let depth = src.h +. ratio *. d.mass.(i) in
    if not (positive depth && d.spent.(i) <= 1.) then invalid_arg "Overspent water layer";
    d.incoming.(i) <- d.incoming.(i) +. (1. -. d.spent.(i)) *. src.dye.(s);
    d.fx.(i) <- (src.h *. src.u.(s) +. ratio *. d.fx.(i)) /. depth;
    d.fy.(i) <- (src.h *. src.v.(s) +. ratio *. d.fy.(i)) /. depth;
    d.spent.(i) <- depth;
    if depth <> d.spent.(first) then equal := false;
    total := !total +. depth;
    d.mass.(i) <- !total
  done;
  let h = if !equal then d.spent.(first) else !total /. float n in
  let trace i s width mg =
    match overlap with
    | None -> ()
    | Some emit ->
        emit { col = k mod p.nx; row = k / p.nx; donor = i-first; recipient = s;
               thickness = width /. float n; velocity_x = d.fx.(i);
               velocity_y = d.fy.(i); dye_mg = mg }
  in
  if !equal then begin
    Array.blit d.fx first dst.u 0 n;
    Array.blit d.fy first dst.v 0 n;
    Array.blit d.incoming first dst.dye 0 n;
    if Option.is_some overlap then
      for s = 0 to n-1 do trace (first+s) s h dst.dye.(s) done
  end else begin
    let donor = ref first and top = ref 0. in
    for s = 0 to n-1 do
      let bottom = if s = n-1 then !total else float (s+1) *. h in
      let u = ref 0. and v = ref 0. and mg = ref 0. in
      while !top < bottom do
        let i = !donor in
        let cut = min bottom d.mass.(i) in
        let width = cut -. !top in
        if not (positive width) then invalid_arg "Cannot resolve a layer boundary";
        u := !u +. width *. d.fx.(i);
        v := !v +. width *. d.fy.(i);
        let carried = width /. d.spent.(i) *. d.incoming.(i) in
        trace i s width carried;
        mg := !mg +. carried;
        top := cut;
        if cut = d.mass.(i) then incr donor
      done;
      dst.u.(s) <- !u /. h;
      dst.v.(s) <- !v /. h;
      dst.dye.(s) <- !mg
    done
  end;
  { dst with h }

let step ?speed ?overlap ?surface ?(crest=infinity) ?(withdrawal=Surface) ?send
    ?(mixing=ordinary) ?(paired=false) ?(refit=false) ?observe ~limit p =
  if not (crest >= 0.) || (crest < infinity && (p.nx < 2 || p.ny < 2)) then
    invalid_arg "An open basin needs at least two cells on each axis and nonnegative crest";
  let dt = interval p limit speed and d = p.change in
  let clear a = Array.fill a 0 (Array.length a) 0. in
  clear d.mass; clear d.fx; clear d.fy; clear d.spent; clear d.incoming;
  let wall_x, mx = collect p dt observe true in
  let wall_y, my = collect p dt observe false in
  let mix_energy = ref 0. and refit_energy = ref 0. in
  let ratio = dt /. p.dx and area = p.dx *. p.dx in
  for k = 0 to Array.length p.cells-1 do
    let c = remap p ratio overlap k in
    let i = k mod p.nx and j = k / p.nx in
    (match surface with Some read -> read i j c.h | None -> ());
    let c = if c.h <= crest then c else
      let h = Outlet.discharge ~withdrawal ~send ~dx:p.dx ~dt ~crest
        ~nx:p.nx ~ny:p.ny ~i ~j ~h:c.h ~u:c.u ~v:c.v ~dye:c.dye in
      { c with h }
    in
    let rate = mixing i j in
    if not (nonnegative rate) then invalid_arg "Invalid mixing rate";
    let volume = area *. c.h in
    if rate > 0. then begin
      let time = T.clock rate dt c.h and before = energy p.column c in
      if paired then Column.damp_pair p.column ~time c.u c.v
      else begin
        Column.damp p.column ~time c.u;
        Column.damp p.column ~time c.v
      end;
      mix_energy := !mix_energy +. volume *. (energy p.column c -. before)
    end;
    if refit then begin
      let change = Column.refit p.column c.u +. Column.refit p.column c.v in
      refit_energy := !refit_energy +. volume *. change
    end;
    check c;
    p.next.(k) <- c
  done;
  let previous = p.cells in
  p.cells <- p.next;
  p.next <- previous;
  { dt; wall_x; wall_y; wall_moment = mx +. my;
    mix_energy = !mix_energy; refit_energy = !refit_energy }
