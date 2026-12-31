open Waterworks
open Instrument
open Trial

let rejected run =
  match run () with
  | exception Invalid_argument _ -> ()
  | _ -> failwith "Expected invalid input to be rejected"

let bytes path water =
  save path water;
  In_channel.with_open_bin path In_channel.input_all

let interrupted path water =
  let trial ?budget () = release ?budget ~until:85 (Rim 1.46) in
  let quiet, wet, whole =
    match batch water [trial ~budget:5 (); trial ~budget:7 (); trial ()] with
    | [quiet; wet; whole] -> quiet, wet, whole
    | _ -> failwith "Expected two interruptions and one complete release"
  in
  assert (quiet.trace.reached = 77. /. 120.);
  assert (bell quiet.trace 1.46 = Unknown);
  assert (bell ~until:quiet.trace.reached quiet.trace 1.46 = No);
  assert (bell wet.trace 1.46 = Yes);
  assert (spill quiet = None && spill wet = None);
  let hit = { index = 8; at = 0.65; faces = [256; 257; 258] } in
  assert (first wet.trace 1.46 = Some hit);
  assert (List.map (fun s -> s.face) wet.trace.steps.(7).sends = hit.faces);
  (* Resume after an odd number of ticks, with water already lost. *)
  save path wet.final;
  let restart = load path in
  assert (clock restart = { tick = 79; hz = 120; first = X });
  assert (revision restart = revision water);
  assert (escaped restart > 0. && escaped restart = escaped wet.final);
  match batch restart [trial (); release ~until:85 Sealed] with
  | [tail; sealed] ->
      assert (spill sealed = Some 0.);
      assert (escaped sealed.final = escaped restart);
      let volume = Option.get (spill tail) in
      assert (volume > 0. && volume < Option.get (spill whole));
      assert (abs_float (volume +. escaped restart -. escaped whole.final) < 1e-14);
      assert (Array.append wet.trace.steps tail.trace.steps = whole.trace.steps);
      assert (bytes path tail.final = bytes path whole.final)
  | _ -> failwith "Expected two continuations"

let corner path water =
  let launch = { (clock water) with first = X } in
  let wall = Rim 1.636 in
  let sealed, y, x =
    match batch water [release ~until:180 Sealed; release ~until:180 wall;
                       release ~launch ~until:180 wall] with
    | [sealed; y; x] -> sealed, y, x
    | _ -> failwith "Expected a sealed trial and both sweep orders"
  in
  assert (Array.length sealed.trace.steps = 110);
  let top = Option.get (peak sealed.trace) in
  assert (top.hits = [{ index = 35; at = 0.875; faces = [287; 479] }]);
  assert (bell sealed.trace top.height = No);
  assert (bell sealed.trace (Float.pred top.height) = Yes);
  assert (spill y = Some 0. && y.trace = sealed.trace);
  assert (Option.get (spill x) > 0.);
  (* Adjacent binary64 heights must survive the trip to the solver.
     The lower trial only needs to reach the corner at tick 105. *)
  let lower = release ~until:105 (Rim (Float.pred top.height)) in
  match batch water [release ~until:180 (Rim top.height); lower] with
  | [equal; lower] ->
      assert (spill equal = Some 0. && equal.trace = sealed.trace);
      assert (bytes path equal.final = bytes path sealed.final);
      let sends = lower.trace.steps.(34).sends in
      assert (List.sort Int.compare (List.map (fun s -> s.face) sends) = [287; 479])
  | _ -> failwith "Expected both adjacent settings"

let () =
  assert (prepare ~budget:2 72 = Stopped { requested_tick = 72; reached_tick = 2 });
  let water = match prepare 72 with
    | Ready w -> w
    | Stopped _ -> failwith "Failed to prepare the release"
  in
  assert (clock water = { tick = 72; hz = 120; first = Y });
  assert (escaped water = 0.);
  rejected (fun () -> prepare ~budget:(-1) 72);
  rejected (fun () -> release ~until:80 (Rim nan));
  rejected (fun () -> batch water [release ~until:71 Sealed]);
  let launch = { (clock water) with hz = 60 } in
  rejected (fun () -> batch water [release ~launch ~until:80 Sealed]);
  (* Two different ticks have the same binary64 date. A zero budget
     must never turn a missed deadline into completed silence. *)
  let launch = { (clock water) with tick = 9_007_199_254_740_988 } in
  let until = launch.tick + 1 in
  assert (float launch.tick /. 120. = float until /. 120.);
  rejected (fun () -> batch water [release ~launch ~budget:0 ~until Sealed]);
  let path = Filename.temp_file "trial" ".water" in
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
    rejected (fun () -> load path);
    interrupted path water;
    corner path water)
