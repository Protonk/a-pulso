open Waterworks
open Trial
open Bottle

let near x y = assert (abs_float (x -. y) < 1e-12)
let report r = Option.get r.dye
let one water job =
  match batch water [job] with
  | [r] -> r
  | _ -> failwith "Expected a single trial"

let reload water =
  let path = Filename.temp_file "waterworks" ".water" in
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
    save path water;
    let copy = load path in
    assert (same_water water copy && masses water = masses copy);
    copy)

(* Hold the gate open by the decision already made, even across a save
   after the first test. Loading a water-only continuation would lose it. *)
let () =
  let water = match prepare 0 with Ready w -> w | _ -> failwith "No initial water" in
  let dx = 10. /. 192. in
  let disk = { x = 85.5 *. dx; y = dx /. 2.; radius = 0.01; layer = Upper } in
  let doses = [Drop { disk; tick = 0; mg = 1. }] in
  let gate = { face = 85; above = 0.; open_height = 1. } in
  let trace = { faces = [90]; after = 0.; until = 2. /. 120. } in
  let job ?budget () = release ~bottle:(plan ~doses ~gate ~trace ()) ?budget ~until:2 Sealed in
  let whole, first = match batch water [job (); job ~budget:1 ()] with
    | [a; b] -> a, b | _ -> failwith "Missing gate experiment"
  in
  assert ((report first).weights = None && spill first = None);
  let w = reload first.final in
  (match batch w [release ~until:2 Sealed] with
   | exception Invalid_argument _ -> ()
   | _ -> failwith "Lost dye on restart");
  let tail = one w (release ~bottle:(plan ~gate ~doses ()) ~until:2 Sealed) in
  assert ((report tail).delivered = 0.);
  assert ((report tail).readings.(0).crest = 1.);
  assert ((report tail).readings.(0) = (report whole).readings.(1));
  assert (same_water whole.final tail.final && masses whole.final = masses tail.final);
  let recorded = settings (report whole) in
  let follow settings = release ~bottle:(plan ~settings ()) ~until:2 Sealed in
  let fixed, shut = match batch w [follow recorded; follow [0., infinity]] with
    | [a; b] -> a, b | _ -> failwith "Missing gate edit"
  in
  assert (same_water tail.final fixed.final && masses tail.final = masses fixed.final);
  assert (spill shut = Some 0. && (report shut).remaining = 1.);
  let weights = Option.get (report whole).weights in
  near weights.(85) 0.;
  near (weights.(90) *. 1.12 *. 500. *. dx *. dx) 0.03076004804215297;
  let replay = plan ~settings:recorded ~trace () in
  let clear = one water (release ~bottle:replay ~until:2 Sealed) in
  assert (same_water whole.final clear.final);
  assert ((report clear).weights = Some weights);
  assert ((report clear).escaped = 0.)

(* Repeat the schedule on resume. Its dates stay absolute. *)
let () =
  let water = match prepare 72 with Ready w -> w | _ -> failwith "Missing preparation" in
  let disk = { x = 0.; y = 0.; radius = 0.01; layer = Lower } in
  let doses = [Pour { disk; from = 0.60; until = 0.65; rate = 80. }] in
  let bottle = plan ~doses () in
  let job ?budget () = release ~bottle ?budget ~until:78 (Rim 1.46) in
  let whole = one water (job ()) in
  let prefix = one water (job ~budget:2 ()) in
  let tail = one (reload prefix.final) (job ()) in
  near (report whole).offered 4.;
  near (report whole).retained 3.;
  near (report whole).delivered 1.;
  near ((report prefix).delivered +. (report tail).delivered) 1.;
  assert (same_water whole.final tail.final && masses whole.final = masses tail.final)

let () =
  let curtain = { axis = Y; line = 48; start = 84; stop = 108 } in
  let job budget = release ~bottle:(plan ~curtain ()) ~budget ~until:2 Sealed in
  let empty, prefix, whole =
    match batch (counterflow ()) [job 0; job 1; job 2] with
    | [a; b; c] -> a, b, c | _ -> failwith "Missing curtain run"
  in
  let first = 1. /. 120. in
  let up = (Option.get (report prefix).readings.(0).crossing).upper.plus in
  assert (curtain_bell empty Upper `Plus 0. = Instrument.Unknown);
  assert (curtain_bell prefix Upper `Plus 0.5 = Instrument.Yes);
  assert (curtain_bell prefix Lower `Minus 0.5 = Instrument.Yes);
  assert (curtain_bell prefix Upper `Plus up = Instrument.Unknown);
  assert (curtain_bell ~until:first prefix Upper `Plus up = Instrument.No);
  assert (curtain_bell ~after:first whole Upper `Plus 1.5 = Instrument.No);
  assert (curtain_bell whole Upper `Plus 1.5 = Instrument.Yes);
  assert (curtain_bell whole Lower `Plus 0. = Instrument.No)

(* The last of these settings acts exactly at the first outlet test.
   A recording this large would exceed a typical argument size limit. *)
let () =
  let n = 50_000 in
  let settings = List.init n (fun i ->
    float (i + 1) /. float (120 * n), if i + 1 = n then 1. else infinity)
  in
  let job = release ~bottle:(plan ~settings ()) ~until:1 Sealed in
  let run = one (counterflow ()) job in
  assert ((report run).readings.(0).crest = 1.);
  assert (Option.get (spill run) > 0.)
