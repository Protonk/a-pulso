(* Release a smooth current hidden from every quarter of the water.
   No hand, spinning axle or outlet acts during the quarter second.
   Each grid integrates the same preparation before moving anything. *)
open Waterworks
open Printf

type memory = Keep | Once | Refit

let pi = Float.pi

(* Average a sine or cosine on a cell. *)
let wave f i count =
  let r = pi /. (2. *. float count) in
  f ((2. *. float i +. 1.) *. r) *. (sin r /. r)

let prepare ~nx ~layers ~direction =
  let ny = nx / 2 and dx = 10. /. float nx in
  let column = Column.make layers in
  (* The exact quarter cancellation is proved in DepthProbe.hidden.
     Avoid giving either sign away through roundoff at a boundary. *)
  let a = Column.prepare column [7, 0.35 *. direction; 9, 0.45 *. direction] in
  if layers = 2 || layers = 4 then begin
    assert (Array.for_all (fun u -> abs_float u < 1e-14) a);
    Array.fill a 0 layers 0.
  end;
  Basin.make ~nx ~ny ~dx ~layers (fun i j ->
    let x = wave sin i nx *. wave cos j ny in
    let y = -0.5 *. wave cos i nx *. wave sin j ny in
    let u = Array.map (( *. ) x) a and v = Array.map (( *. ) y) a in
    (* One mg uniformly in the upper half of the square
       [6.25,7.5] x [1.25,2.5] m. All tested grids meet its edges. *)
    let side = nx / 8 in
    let wet = 5*side <= i && i < 6*side && side <= j && j < 2*side in
    let dye = Array.init layers (fun k ->
      if wet && k < layers/2 then 2. /. float (side*side*layers) else 0.) in
    { h = 1.12; u; v; dye })

let close x y =
  if not (abs_float (x -. y) <= 2e-10 *. max 1. (abs_float y))
  then failwith (sprintf "Conservation check failed: %.14g vs %.14g" x y)

let run nx layers hz direction memory =
  let p = prepare ~nx ~layers ~direction in
  let start = Basin.inventory p in
  close start.volume 56.;
  close start.mg 1.;
  let east = ref 0. and west = ref 0. and dose = ref 0. in
  let cross (t : Basin.transfer) =
    if t.x_face && t.i + 1 = 3*nx/4 then begin
      if t.volume > 0. then east := !east +. t.volume
      else west := !west -. t.volume;
      dose := !dose +. t.mg
    end
  in
  let steps = ref 0 and refit_energy = ref 0. in
  for _ = 1 to hz/4 do
    let remaining = ref (1. /. float hz) in
    while !remaining > 0. do
      let refit = memory = Refit || (memory = Once && !steps = 0) in
      let report = Basin.step ~refit ~observe:cross ~limit:!remaining p in
      incr steps;
      refit_energy := !refit_energy +. report.refit_energy;
      if !remaining -. report.dt >= !remaining then failwith "Clock failed to advance";
      remaining := !remaining -. report.dt
    done
  done;
  let finish = Basin.inventory p in
  close finish.volume start.volume;
  close finish.mg start.mg;
  let over = ref 0. and below = ref 0. and water = ref 0. in
  for j = 0 to Basin.ny p - 1 do
    for i = 0 to nx - 1 do
      let c = Basin.cell p i j in
      if i >= 3*nx/4 then begin
        water := !water +. c.h *. Basin.dx p ** 2.;
        over := Array.fold_left (+.) !over c.dye
      end;
      for k = layers/2 to layers-1 do below := !below +. c.dye.(k) done
    done
  done;
  close !over !dose;
  close !water (14. +. !east -. !west);
  (* Each contact acts on a fresh copy of the water we just read. *)
  let probe contact =
    let branch = Basin.copy p in
    let reading = Rotor.couple branch ~contact ~dt:(1. /. 120.) (Free 0.) in
    let later = Basin.inventory branch in
    close later.volume finish.volume;
    close later.mg finish.mg;
    close (later.kinetic -. finish.kinetic) reading.water_work;
    reading.omega
  in
  let halves = probe Halves and cosine = probe Cosine in
  let label = match memory with Keep -> "keep" | Once -> "once" | Refit -> "each" in
  printf "%3d %3d %4d  %s %-4s %4d  %10.5f  %10.5f  %10.6f  %10.4g  %+13.6g  %+13.6g  %+.7f\n%!"
    nx layers hz (if direction < 0. then "-" else "+") label !steps
    (1000. *. !east) (1000. *. !west) (1000. *. !over) (1000. *. !below)
    halves cosine !refit_energy;
  !east, !west, !over, halves, cosine

let () =
  print_endline "At 0.25 s. Water crosses x=7.5 m. Two independent free contacts follow.";
  print_endline "Both speeds in rad/s. Refit energy change per water density in m^5/s^2.";
  print_endline " NX   N   Hz  sign    steps      +x (L)      -x (L)   east (ug)  below (ug)      halves         cosine     refit E";
  match Array.to_list Sys.argv with
  | [_] ->
      let release n = run 48 n 120 1. Keep in
      List.iter (fun n ->
        let result = release n in
        assert (result = (0.,0.,0.,0.,0.))
      ) [2;4];
      let _,_,_,_,six = release 6 in
      let east,west,dose,halves,cosine = release 8 in
      let _,_,_,_,ten = release 10 in
      ignore (release 16);
      let _,_,once,_,smooth = run 48 8 120 1. Once in
      let _,_,each,_,_ = run 48 8 120 1. Refit in
      let e,w,d,h,c = run 48 8 120 (-1.) Keep in
      close east e; close west w; close halves (-.h); close cosine (-.c);
      assert (east > west && west > 0. && d > dose && dose > 10. *. once && each > 0.);
      assert (halves < 0. && six > 0. && cosine < 0. && ten < 0.);
      assert (abs_float smooth > 100. *. abs_float cosine);
      ignore (run 48 8 240 1. Keep);
      ignore (run 96 8 240 1. Keep)
  | [_;width;n;clock] ->
      let nx = int_of_string width and layers = int_of_string n and hz = int_of_string clock in
      if nx < 48 || nx mod 8 <> 0 || hz < 4 || hz mod 4 <> 0 then
        invalid_arg "Use NX divisible by eight (at least 48) and Hz divisible by four";
      ignore (run nx layers hz 1. Keep)
  | _ -> invalid_arg "Usage: layers.exe [NX layers Hz]"
