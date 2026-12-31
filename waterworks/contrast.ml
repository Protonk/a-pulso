(* Three experiments with a bottle. Water volumes in the trace are m³,
   curtain readings are litres and all dye masses are mg. *)
open Waterworks
open Trial
open Bottle
open Printf

let dx = 10. /. 192.
let centre i = (float i +. 0.5) *. dx
let drop tick layer mg x y =
  Drop { tick; mg; disk = { x; y; radius = 0.01; layer } }

let near ?(tol = 1e-12) label measured expected =
  if not (abs_float (measured -. expected) <= tol) then
    failwith (sprintf "%s measured %.12g, expected %.12g" label measured expected)

let prepare_at tick =
  match prepare tick with
  | Ready water -> water
  | Stopped { reached_tick; _ } ->
      failwith (sprintf "Requested tick %d but reached only %d" tick reached_tick)

let pair water a b =
  match batch water [a; b] with
  | [x; y] when spill x <> None && spill y <> None -> x, y
  | _ -> failwith "Both releases must reach the requested date"

let unchanged (a : Trial.run) (b : Trial.run) =
  if a.trace <> b.trace || not (same_water a.final b.final) then
    failwith "The passive dose changed the water or its recorded steps"

let report run =
  match run.dye, masses run.final with
  | Some r, Some dye ->
      near "Mass left in the pool (mg)" (Array.fold_left (+.) 0. dye)
        (r.initial +. r.delivered -. r.escaped);
      r
  | _ -> failwith "Missing bottle readings or final masses"

(* Select sends at their own test, before any merging outside the pool. *)
let cup selection run =
  let r = report run in
  let ml = ref 0. and mg = ref 0. in
  Array.iteri (fun i (step : Instrument.step) ->
    if selection.after < step.time && step.time <= selection.until then
      List.iter2 (fun (send : Instrument.send) amount ->
        if List.mem send.face selection.faces then (
          ml := !ml +. 1e6 *. send.volume;
          mg := !mg +. amount
        )
      ) step.sends r.readings.(i).recovered
  ) run.trace.steps;
  !ml, !mg

let curtain_test () =
  let curtain = { axis = Y; line = 48; start = 84; stop = 108 } in
  let mark layer =
    let doses = [drop 0 layer 1. (centre 96) 2.5] in
    release ~bottle:(plan ~curtain ~doses ()) ~until:1 (Rim 1.46)
  in
  let up, down = pair (counterflow ()) (mark Upper) (mark Lower) in
  unchanged up down;
  let crossing run =
    if spill run <> Some 0. then failwith "Unexpected spill during counterflow";
    if curtain_bell run Upper `Plus 0.5 <> Instrument.Yes ||
       curtain_bell run Lower `Minus 0.5 <> Instrument.Yes ||
       Instrument.bell run.trace 1.46 <> Instrument.No then
      failwith "Expected both directions to ring and the outer rim to stay silent";
    match (report run).readings with
    | [| { crossing = Some c; _ } |] when c.counterflow ->
        near "Upper flow (L)" c.upper.plus 1.;
        near "Lower flow (L)" c.lower.minus 1.;
        near "Reverse flow (L)" (c.upper.minus +. c.lower.plus) 0.;
        c
    | _ -> failwith "Expected one simultaneous counterflow"
  in
  let a = crossing up and b = crossing down in
  (* The disk straddles the line. Half its mass starts in the donor
     cell. The layer speed is 0.192 / 1.12 metres per second. *)
  let expected = 0.5 *. (0.192 /. 1.12) /. (120. *. dx) in
  near "Upper dose across the curtain (mg)" a.upper.dye_plus expected;
  near "Lower dose across the curtain (mg)" b.lower.dye_minus expected;
  near "Dye from the unmarked layer (mg)" (a.lower.dye_minus +. b.upper.dye_plus) 0.;
  printf "One tick at y = 2.50 m. No net flow. The rim stays dry.\n";
  printf "  Both half-litre bells ring.\n";
  printf "  Simultaneous crossings  upper +%.6f L  lower -%.6f L\n" a.upper.plus a.lower.minus;
  printf "  A 1 mg disk straddles the line. Expect %.6f µg to cross.\n" (1000. *. expected);
  printf "  Upper drop  +%.6f µg    Lower drop  -%.6f µg\n"
    (1000. *. a.upper.dye_plus) (1000. *. b.lower.dye_minus)

let first_spill () =
  let water = prepare_at 72 in
  let trace = { faces = [256; 257; 258]; after = 0.6; until = 0.65 } in
  let trial ?bottle () = release ?bottle ~until:78 (Rim 1.46) in
  let plain, traced = pair water (trial ()) (trial ~bottle:(plan ~trace ()) ()) in
  unchanged plain traced;
  let hit = Instrument.{ index = 8; at = trace.until; faces = trace.faces } in
  if Instrument.first plain.trace 1.46 <> Some hit then failwith "Unexpected first spill";
  let weights = Option.get (report traced).weights in
  let ml, _ = cup trace traced in
  near ~tol:5e-7 "First spill (mL)" ml 0.807149;
  printf "\nAt %.3f s the first %.6f mL leaves through right lanes 64–66.\n" trace.until ml;
  (* Each 1 mg disk fits in one upper cell, so its predicted recovery
     in mg equals that cell's fraction of mass sent to the selection. *)
  let mark i j = trial ~bottle:(plan ~doses:[drop 72 Upper 1. (centre i) (centre j)] ()) () in
  let hand, wall = pair water (mark 182 86) (mark 191 65) in
  let test run i j expected =
    unchanged plain run;
    near "Delivered disk (mg)" (report run).delivered 1.;
    let _, mg = cup trace run in
    let prediction = weights.(j * 192 + i) in
    near "Forward and backward recovery (mg)" mg prediction;
    near ~tol:(if expected = 0. then 0. else 5e-7) "Recovered dose (µg)" (1000. *. mg) expected;
    printf "  Upper (%d, %d)  predicted %.6f µg  collected %.6f µg\n"
      i j (1000. *. prediction) (1000. *. mg)
  in
  test hand 182 86 0.;
  test wall 191 65 0.234655

let remote_gate () =
  let water = prepare_at 0 in
  let gate = { face = 85; above = 0.; open_height = 1. } in
  let trial bottle = release ~bottle ~until:2 Sealed in
  (* One mg/L throughout the upper half of the marked cell. *)
  let mark i = drop 0 Upper (1.12 *. dx *. dx *. 500.) (centre i) (centre 0) in
  let live, withheld =
    pair water (trial (plan ~gate ~doses:[mark 85] ())) (trial (plan ~gate ()))
  in
  let recorded = settings (report live) in
  if recorded <> [1. /. 120., infinity; 2. /. 120., 1.] || spill withheld <> Some 0.
  then failwith "Expected only the marked gate to open on the second test";
  let replay doses = trial (plan ~settings:recorded ~doses ()) in
  let clear, diagnostic = pair water (replay []) (replay [mark 90]) in
  unchanged live clear;
  unchanged clear diagnostic;
  let collect = cup { faces = [90]; after = 0.; until = 2. /. 120. } in
  let ml, trigger = collect live and dry, _ = collect withheld in
  let replayed, _ = collect clear and _, local = collect diagnostic in
  near ~tol:5e-7 "Lane 90 (mL)" ml 30.760048;
  near ~tol:0. "Trigger dye (mg)" trigger 0.;
  near "Local dye (mg)" local (ml /. 1000.);
  printf "\nA drop at lane 85 opens the rim. Lane 90 sends %.6f mL with %.6f mg of that drop.\n" ml trigger;
  printf "  Withhold the drop  live gate %.6f mL  recorded openings %.6f mL\n" dry replayed;
  printf "  Mark lane 90 at 1 mg/L on the recorded openings  %.6f mg recovered\n" local

let () =
  try curtain_test (); first_spill (); remote_gate () with
  | Failure msg | Invalid_argument msg | Sys_error msg ->
      eprintf "Contrast experiment failed. %s\n" msg;
      exit 1
