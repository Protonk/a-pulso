(* Push still water once. The two signed weights agree on each half's
   mean and mean square, including after projection onto the slabs.
   The unperturbed weight matches their impulse but costs less work. *)
open Waterworks
open Printf

let near ?(tol=2e-11) x y =
  if not (abs_float (x -. y) <= tol *. max 1. (abs_float y)) then
    failwith (sprintf "Push check failed: %.15g vs %.15g" x y)

let weights n sign =
  let column = Column.make n and tilt = sqrt 2. -. 1. in
  let f = Column.prepare column [7, 7. /. 32.; 9, 9. /. 32.] in
  let mean, difference = Column.moments column f in
  near mean 0.; near difference 0.;
  (* These coarser slabs see exact zeros by DepthProbe.hidden. *)
  if n <= 4 then begin
    Array.iter (near 0.) f;
    Array.fill f 0 n 0.
  end;
  Array.mapi (fun k x ->
    let w = 1. +. (if k < n/2 then tilt else -.tilt) +. sign *. x in
    assert (w > 0.);
    w) f

let wave f i count =
  let r = Float.pi /. (2. *. float count) in
  f ((2. *. float i +. 1.) *. r) *. (sin r /. r)

type kick = Average | Balanced

(* Centred mass flux differentiates the two waves with factors
   sin θ and sin (2θ), where θ = π/nx. Scale the x velocity only,
   using 2 cos θ sin θ = sin (2θ). The normal waves extend oddly
   across each wall, so the same calculation includes the corners. *)
let prepare kick nx layers sign =
  let ny = nx/2 and dx = 10. /. float nx and w = weights layers sign in
  let scale = match kick with Average -> 1. | Balanced -> cos (Float.pi /. float nx) in
  Basin.make ~nx ~ny ~dx ~layers (fun i j ->
    let x = 0.25 *. scale *. wave sin i nx *. wave cos j ny in
    let y = -0.125 *. wave cos i nx *. wave sin j ny in
    { h = 1.12; u = Array.map (( *. ) x) w; v = Array.map (( *. ) y) w;
      dye = Array.make layers 0. })

(* Angular impulse of the push about the axle, using cell centres. *)
let angular p =
  let dx = Basin.dx p and column = Basin.column p in
  let centre i = (float i +. 0.5) *. dx in
  let total = ref 0. in
  for j = 0 to Basin.ny p - 1 do
    for i = 0 to Basin.nx p - 1 do
      let c = Basin.cell p i j in
      let u,_ = Column.moments column c.u and v,_ = Column.moments column c.v in
      total := !total +. c.h *. ((centre i -. 5.) *. v -. (centre j -. 2.5) *. u)
    done
  done;
  !total *. dx *. dx

type memory = Keep | First | At240 | Each
type trial = {
  work : float; impulse : float; omega : float array; locked : float;
  east : float; west : float;
  donor : float array; recipient : float array; after : float array;
  recipient_y : float array; shift : float array; first : float
}

let run ?(kick=Average) nx layers hz speed damp memory sign =
  let p = prepare kick nx layers sign and limit = 1. /. float hz in
  let work = (Basin.inventory p).kinetic and impulse = angular p in
  (* Contacts are separate experiments, never part of the delay. *)
  let probe drive = Rotor.couple (Basin.copy p) ~contact:Halves ~dt:(1. /. 120.) drive in
  let free () = (probe (Free 0.)).omega in
  let omega = [|free (); 0.; 0.; 0.; 0.|] in
  let east = ref 0. and west = ref 0. in
  let observe (t : Basin.transfer) =
    if t.x_face && t.i+1 = 3*nx/4 && t.j < nx/4 && t.slab < layers/2 then
      if t.volume > 0. then east := !east +. t.volume else west := !west -. t.volume
  in
  (* Follow exactly the same pieces twice. The upper donors need not
     end at the midpoint of the new column. Upper recipients do. *)
  let field () = Array.make (nx * (nx/2)) 0. in
  let donor = field () and recipient = field () and after = field () in
  let recipient_y = field () and shift = field () and first = ref 0. in
  let overlap (s : Basin.slice) =
    let k = s.row * nx + s.col and amount = s.thickness *. s.velocity_x in
    if s.donor < layers/2 then donor.(k) <- donor.(k) +. amount;
    if s.recipient < layers/2 then begin
      recipient.(k) <- recipient.(k) +. amount;
      recipient_y.(k) <- recipient_y.(k) +. s.thickness *. s.velocity_y;
      if s.donor >= layers/2 then shift.(k) <- shift.(k) -. s.thickness
    end else if s.donor < layers/2 then shift.(k) <- shift.(k) +. s.thickness
  in
  let mixing = if damp then None else Some (fun _ _ -> 0.) in
  for tick = 1 to hz/4 do
    let refit = match memory with
      | Keep -> false | First -> tick = 1 | At240 -> tick = hz/240 | Each -> true
    in
    let overlap = if tick = 1 then Some overlap else None in
    let report = Basin.step ?speed ?overlap ?mixing ~refit ~observe ~limit p in
    if report.dt <> limit then failwith "Increase Hz to avoid subdivision";
    if tick = 1 then begin
      first := free ();
      Array.iteri (fun k _ ->
        let c = Basin.cell p (k mod nx) (k / nx) in
        let upper u =
          let m,s = Column.moments (Basin.column p) u in
          c.h *. (m +. s) /. 2. in
        after.(k) <- upper c.u;
        if not damp then begin
          near after.(k) recipient.(k);
          near (upper c.v) recipient_y.(k)
        end) after
    end;
    if tick = hz/120 then omega.(1) <- free ();
    if tick = hz/24 then omega.(2) <- free ();
    if tick = hz/8 then omega.(3) <- free ()
  done;
  near (Basin.inventory p).volume 56.;
  omega.(4) <- free ();
  let locked = (probe (Driven 0.)).angular_impulse in
  { work; impulse; omega; locked; east = !east; west = !west; donor; recipient; after;
    recipient_y; shift; first = !first }

let peak a b =
  let gap = ref 0. in
  Array.iter2 (fun x y -> gap := max !gap (abs_float (x -. y))) a b;
  !gap

let matched fire =
  let a = fire (-1.) and b = fire 1. in
  near a.work b.work; near a.impulse b.impulse; near a.omega.(0) b.omega.(0);
  a,b

let pair run speed damp memory =
  let a,b = matched (run speed damp memory) in
  if Option.is_some speed then near (peak a.donor b.donor) 0.;
  let face = if Option.is_some speed then "4 m/s" else "local" in
  let fit = match memory with Keep -> "keep" | First -> "first" | At240 -> "1/240" | Each -> "each" in
  printf "%5s  %3s  %5s  %9.2g %9.2g %9.2g" face (if damp then "on" else "off") fit
    (peak a.donor b.donor) (peak a.recipient b.recipient) (peak a.after b.after);
  for i = 1 to 4 do printf " %+10.5f" (1e6 *. (a.omega.(i) -. b.omega.(i))) done;
  let net t = t.east -. t.west in
  printf " %+10.5f %+10.5f\n%!" (1e6 *. (a.locked -. b.locked)) (1e6 *. (net a -. net b));
  a,b

let controls nx layers hz =
  printf "\n%d x %d, %d slabs, %d Hz\n" nx (nx/2) layers hz;
  print_endline " Face  Mix    Fit      donor recipient     after      1/120       1/24        1/8        1/4     locked       east";
  let run = run nx layers hz in
  let test = pair run in
  let a,b = test None true Keep in
  let mid = run None true Keep 0. in
  near a.impulse mid.impulse; near a.omega.(0) mid.omega.(0);
  if layers <= 4 then assert (a = mid && b = mid)
  else begin
    assert (a.work > mid.work);
    let cold,other = test None false Keep in
    near (peak a.recipient cold.recipient) 0.;
    near (peak b.recipient other.recipient) 0.;
    let fixed,opposite = test (Some 4.) false Keep in
    let mixed,_ = test (Some 4.) true Keep in
    near (peak fixed.recipient mixed.recipient) 0.;
    if nx = 48 && layers = 8 && hz = 240 then begin
      assert (peak fixed.recipient opposite.recipient > 1e-9);
      assert (cold.omega.(4) < other.omega.(4));
      assert (a.omega.(4) -. b.omega.(4) > 70e-6 && a.locked < b.locked);
      assert (a.east -. a.west > b.east -. b.west +. 0.0003)
    end;
    let edits = if hz > 240 && hz mod 240 = 0 then [First; At240; Each] else [First; Each] in
    List.iter (fun memory ->
      let x,y = test None true memory in
      near (peak x.after a.after) 0.; near (peak y.after b.after) 0.) edits
  end;
  print_endline "Push       work        impulse     initial       final      locked       east       west    (local on keep)";
  List.iter (fun (name,t) ->
    printf "%4s  %10.8f  %+12.8f %+.9f %+.9f %+.9f %10.6f %10.6f\n%!"
      name t.work t.impulse t.omega.(0) t.omega.(4) t.locked (1000. *. t.east) (1000. *. t.west)
  ) (if layers <= 4 then ["all",mid] else ["-",a; "base",mid; "+",b])

(* Compare the observed upper-to-lower crossing with the excess of
   provisional upper depth over half the new depth. The two halves
   have mean weights 1 ± tilt, so the excess is −h dt tilt/(2 dx)
   times the unweighted east-minus-west plus south-minus-north speed.
   See Water.Launch.shift for this identity before rounding. *)
let midpoint kick nx hz tol a b =
  let ny = nx/2 and theta = Float.pi /. float nx and dx = 10. /. float nx in
  let residual = match kick with
    | Average -> 2. *. sin theta -. sin (2. *. theta)
    | Balanced -> 0. in
  let amplitude = -1.12 *. (sqrt 2. -. 1.) *. residual /. (16. *. dx *. float hz) in
  let largest = ref 0. and wall = ref 0. in
  List.iter (fun t ->
    Array.iteri (fun k shift ->
      let i = k mod nx and j = k / nx in
      near ~tol shift (amplitude *. wave cos i nx *. wave cos j ny);
      largest := max !largest (abs_float shift);
      if i = 0 || j = 0 || i = nx-1 || j = ny-1 then
        wall := max !wall (abs_float shift)) t.shift
  ) [a;b];
  !largest,!wall

let balance nx layers hz =
  printf "\n%d x %d, %d slabs, %d Hz. Common 4 m/s speed, no refit.\n" nx (nx/2) layers hz;
  print_endline "Balanced scales the cell average x velocity by cos(pi/NX). Within each signed pair,";
  print_endline "initial work (m^5/s^2) and angular impulse (m^5/s) per density agree.";
  print_endline "Peak first-step shift in m (all cells and wall cells), then peak absolute gaps in";
  print_endline "upper recipient momentum before mixing per area and density (m^2/s).";
  print_endline "Free hoop (-) minus (+) in urad/s after one step and 1/4 s. Contacts last 1/120 s on copies.";
  print_endline "Kick     Mix       work      impulse     shift      wall   x recip   y recip       step        1/4";
  let tol = 12. *. Float.epsilon *. float layers in
  let measure kick damp =
    let a,b = matched (run ~kick nx layers hz (Some 4.) damp Keep) in
    let shift,wall = midpoint kick nx hz tol a b in
    let x = peak a.recipient b.recipient and y = peak a.recipient_y b.recipient_y in
    near ~tol (peak a.donor b.donor) 0.;
    let first = a.first -. b.first and last = a.omega.(4) -. b.omega.(4) in
    if kick = Balanced then begin
      near ~tol x 0.; near ~tol y 0.;
      if not damp then near ~tol first 0.
    end;
    if (nx = 48 || nx = 96) && layers = 8 && hz = 240 then begin
      if kick = Average then begin
        assert (wall > 1e-8 && x > 1e-9 && y > 1e-9);
        if not damp then assert (first > 1e-12)
      end;
      if damp then assert (last > 70e-6) else assert (last < -0.1e-6)
    end;
    printf "%-8s %3s %10.8f %+12.8f %9.2g %9.2g %9.2g %9.2g %+10.4g %+10.5f\n%!"
      (if kick = Average then "average" else "balanced") (if damp then "on" else "off")
      a.work a.impulse shift wall x y (1e6 *. first) (1e6 *. last);
    a
  in
  List.iter (fun damp ->
    let original = measure Average damp in
    let corrected = measure Balanced damp in
    assert (original.work > corrected.work && original.impulse > corrected.impulse)
  ) [false; true]

let explain_controls () =
  print_endline "Each hoop contact lasts 1/120 s on a copy. The cut is at x=7.5 m, y<2.5 m in the top half.";
  print_endline "First step shows peak absolute gap in upper x momentum per area and density (m^2/s).";
  print_endline "Signed gaps take (-) minus (+). Free hoop speeds in urad/s by delay in seconds,";
  print_endline "then locked impulse (1e-6 m^5/s) and net east (mL) at 1/4 s. First refits after one step.";
  print_endline "Individual pushes give work (m^5/s^2), impulse (m^5/s), free speeds (rad/s),";
  print_endline "locked impulse (m^5/s) and gross transfers (L). Work and impulses are per density."

let () =
  let args experiment width n clock =
    let nx = int_of_string width and hz = int_of_string clock in
    if nx < 48 || nx mod 8 <> 0 || hz < 120 || hz mod 120 <> 0 then
      invalid_arg "Use NX divisible by 8 (at least 48) and Hz a positive multiple of 120";
    experiment nx (int_of_string n) hz in
  match Array.to_list Sys.argv with
  | [_] ->
      explain_controls ();
      List.iter (fun n -> controls 48 n 240) [2;4;8;16];
      balance 48 8 240
  | [_;"--balanced"] -> balance 48 8 240
  | [_;"--balanced";width;n;clock] -> args balance width n clock
  | [_;width;n;clock] -> explain_controls (); args controls width n clock
  | _ -> invalid_arg "Usage: pushes.exe [--balanced] [NX layers Hz]"
