open Waterworks
open Instrument

let rejected run =
  match run () with
  | exception Invalid_argument _ -> ()
  | _ -> failwith "Expected invalid input to be rejected"

let dt = 1. /. 512.
let start = 0.75
let time n = start +. float_of_int n *. dt

let sample n readings =
  let rim = Array.make 576 1.12 in
  List.iter (fun (face, depth) -> rim.(face) <- depth) readings;
  { time = time n; dt; rim; sends = [] }

let run =
  let steps = [|
    sample 1 [42, 1.62; 43, 1.61];
    sample 2 [0, 1.64; 480, 1.64; 42, 1.63];
    sample 3 [43, 1.64]
  |] in
  { start; requested = time 3; reached = time 3; steps }

let () =
  let one = { index = 1; at = time 1; faces = [42; 43] } in
  let two = { index = 2; at = time 2; faces = [0; 480] } in
  let three = { index = 3; at = time 3; faces = [43] } in
  assert (first run 1.60 = Some one);
  assert (first run 1.62 = Some { two with faces = [0; 42; 480] });
  assert (first ~faces:[480; 0; 480] run 1.63 = Some two);
  assert (peak run = Some { height = 1.64; hits = [two; three] });
  assert (peak ~after:(time 2) run = Some { height = 1.64; hits = [three] });
  assert (bell run 1.64 = No);
  assert (bell run (Float.pred 1.64) = Yes);
  assert (bell ~faces:[42] run 1.63 = No);
  assert (bell ~after:(time 1) ~until:(time 2) ~faces:[43] run 1.6 = No);
  assert (bell ~until:(time 1) run 1.61 = Yes);
  assert (bell ~until:(time 1) run 1.62 = No);
  let stopped = { run with reached = time 1; steps = [| run.steps.(0) |] } in
  assert (bell stopped 1.61 = Yes);
  assert (bell stopped 1.62 = Unknown);
  assert (bell ~until:(time 1) stopped 1.62 = No);
  assert (first stopped 1.62 = None);
  assert (peak ~after:(time 1) stopped = None);
  let empty = { run with reached = start; steps = [||] } in
  assert (bell empty 0. = Unknown);
  assert (peak empty = None);
  assert (bell { empty with requested = start } 0. = No)

let () =
  let first_step = run.steps.(0) in
  let bad s =
    rejected (fun () -> validate { run with steps = [| s; run.steps.(1); run.steps.(2) |] })
  in
  bad { first_step with dt = 0. };
  bad { first_step with time = start };
  bad { first_step with dt = dt /. 2. };
  bad { first_step with rim = [||] };
  bad (sample 1 [575, nan]);
  bad (sample 1 [575, 0.]);
  bad (sample 1 [479, 1.6]);
  bad { first_step with sends = [{ face = 576; volume = 1. }] };
  bad { first_step with sends = [{ face = 0; volume = infinity }] };
  let send = { face = 0; volume = 0.00001 } in
  bad { first_step with sends = [send; send] };
  let corner s = { s with sends = [send; { send with face = 480 }] } in
  validate { run with steps = Array.map corner run.steps };
  rejected (fun () -> validate { run with reached = time 2 });
  rejected (fun () -> validate { run with requested = nan });
  rejected (fun () -> bell ~faces:[] run 1.);
  rejected (fun () -> bell ~faces:[-1] run 1.);
  rejected (fun () -> bell ~until:(time 4) run 1.);
  rejected (fun () -> first ~after:(time 2) ~until:(time 1) run 1.);
  rejected (fun () -> first run nan)

let () =
  (* The search sees only a bell. Eight midpoint queries suffice for
     these endpoints, even though a first hit and the peak may differ. *)
  let count = ref 0 in
  let listen setting = incr count; bell run setting in
  let low, high = Option.get (bisect ~low:1.46 ~high:1.65 listen) in
  assert (!count = 10);
  assert (low < 1.64 && 1.64 <= high && high -. low < 0.001);
  assert (bisect ~low:1.1 ~high:1.6 listen = None);
  assert (bisect ~low:1.65 ~high:1.7 listen = None);
  let incomplete = function 1. -> Yes | 2. -> No | _ -> Unknown in
  assert (bisect ~low:1. ~high:2. incomplete = None);
  let exact x = if x < 1.5 then Yes else No in
  assert (bisect ~width:0.125 ~low:1. ~high:2. exact = Some (1.4375, 1.5));
  assert (bisect ~width:1e-30 ~low:(Float.pred 1.5) ~high:1.5 exact = None);
  rejected (fun () -> bisect ~width:0. ~low:1. ~high:2. exact)

type arrival = Early | Late | Silent

let () =
  let histories = ["120"; "240"; "480"; "960"] in
  let all = histories @ ["later"] in
  let readings = ["120", (Yes, Yes); "240", (Yes, No); "480", (No, No);
                  "960", (No, No); "later", (Yes, Yes)] in
  let answers = ["120", Early; "240", Late; "480", Silent; "960", Silent; "later", Late] in
  let proof = recover ~histories ~readings ~answers in
  let valid = check ~histories ~readings ~answers in
  assert (valid proof);
  let table = match proof with Table t -> t | Conflict _ -> assert false in
  assert (List.length table = 3 && valid (Table (List.rev table)));
  assert (not (valid (Table (List.tl table))));
  assert (not (valid (Table (List.hd table :: table))));
  assert (not (valid (Table (((No, Yes), Silent) :: table))));
  assert (not (valid (Conflict ("120", "later"))));
  assert (not (valid (Conflict ("480", "960"))));
  let conflict = recover ~histories:all ~readings ~answers in
  assert (check ~histories:all ~readings ~answers conflict);
  assert (check ~histories:all ~readings ~answers (Conflict ("later", "120")));
  assert (not (check ~histories:all ~readings ~answers proof));
  let repeat = ("120", (Yes, Yes)) :: readings in
  assert (recover ~histories ~readings:repeat ~answers = proof);
  rejected (fun () -> recover ~histories:all ~readings ~answers:(List.tl answers));
  rejected (fun () -> recover ~histories:all ~readings ~answers:(("480", Early) :: answers));
  rejected (fun () -> recover ~histories:all ~readings:(("120", (Yes, No)) :: readings) ~answers)
