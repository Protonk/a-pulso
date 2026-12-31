(* Listen to the same release on several clocks. Keep the crossing
   dates and heights for checking what the bells alone can tell us. *)
open Waterworks
open Trial
open Instrument
open Printf

let original = { tick = 72; hz = 120; first = Y }
let delayed = { original with tick = 74 }
let odd = { original with tick = 73 }
let reversed = { odd with first = X }

(* Reference readings rounded after the runs, in metres, litres and mL. *)
let clocks = [
  120, (1.635221, 13.593556, 29.233581);
  240, (1.622505, 11.545889, 0.474217);
  480, (1.616996, 10.678877, 0.);
  960, (1.614401, 10.277539, 0.);
]

let near quantity value reference =
  if not (abs_float (value -. reference) <= 0.0000005) then
    failwith (sprintf "%s measured %.12g, expected %.6f" quantity value reference)

let name c = sprintf "%d Hz tick %d" c.hz c.tick
let reply = function Yes -> "yes" | No -> "no" | Unknown -> "unknown"
let bells t =
  match bell t 1.620 with
  | Yes -> Yes, Some (bell t 1.630)
  | answer -> answer, None
let first_ring t = Option.map (fun h -> h.at) (first t 1.620)
let arrival t =
  match first_ring t with
  | Some date -> if date <= 0.85 then "early" else "late"
  | None -> "absent"

let maximum t =
  match peak t with
  | Some p -> p.height
  | None -> failwith "The sealed run has no wall samples"

let evidence histories readings answers =
  let proof = recover ~histories ~readings ~answers in
  if not (check ~histories ~readings ~answers proof) then failwith "Invalid evidence";
  proof

let tell_time sealed starts =
  let all = starts @ [delayed] in
  let column read = List.map (fun c -> name c, read (sealed c)) all in
  let readings = column bells and answers = column arrival in
  let four = List.map name starts and five = List.map name all in
  printf "\nCan two bells tell when 1.620 m was crossed? Early means by 0.850 s.\n";
  let one = List.map (fun (id, (low, _)) -> id, low) readings in
  (match evidence four one answers with
   | Conflict (a, b) ->
       printf "  The lower bell alone cannot distinguish %s from %s.\n" a b
   | Table _ -> failwith "A single height should leave a conflict");
  (match evidence four readings answers with
   | Table rows when List.length rows = 3 ->
       List.iter (fun ((a, b), answer) ->
         printf "  1.620 m %-3s  1.630 m %-8s  -> %s\n"
           (reply a) (Option.fold ~none:"unasked" ~some:reply b) answer
       ) rows
   | _ -> failwith "Expected three distinct readings for the four clocks");
  (match evidence five readings answers with
   | Conflict (a, b) when a = name original && b = name delayed ->
       (match first_ring (sealed original), first_ring (sealed delayed) with
        | Some early, Some late when early = 101. /. 120. && late = 103. /. 120.
              && maximum (sealed original) = maximum (sealed delayed) ->
            printf "  Both bells ring. The peak stays fixed. The first crossing moves.\n";
            printf "  %s  %.6f s (early)     %s  %.6f s (late)\n" a early b late
        | _ -> failwith "The two-tick delay should shift the crossing and preserve the peak")
   | _ -> failwith "Expected the delayed release to defeat the table");
  let timed = column (fun t -> bell ~until:0.85 t 1.620, bell t 1.620) in
  match evidence five timed answers with
  | Table rows ->
      printf "  Listen at 1.620 m through 0.850 s and through 1.500 s. All five fit.\n";
      List.iter (fun ((a, b), answer) ->
        printf "  0.850 s %-3s  1.500 s %-3s  -> %s\n" (reply a) (reply b) answer
      ) rows
  | Conflict _ -> failwith "The timed bell failed to resolve the conflict"

let search t =
  let queries = ref 0 in
  let listen height = incr queries; bell t height in
  match bisect ~low:1.460 ~high:1.650 listen with
  | None -> failwith "The ringing and silent settings did not bracket a peak"
  | Some (low, high) ->
      let top = maximum t in
      if not (low < top && top <= high && high -. low < 0.001
              && !queries = 10 && bell t top = No) then
        failwith "The hidden peak failed the bounded search or rang at equality";
      printf "At 120 Hz, %d midpoint queries put the peak in (%.12g, %.12g] m. Measured %.6f m.\n"
        (!queries - 2) low high top

(* At a corner the solver can send the other face immediately. Compare
   the complete list of simultaneous releases, independent of send order. *)
let compare_open sealed height opened =
  let sent = Array.find_mapi (fun i s ->
    if s.sends = [] then None else
    let faces = List.sort Int.compare (List.map (fun x -> x.face) s.sends) in
    Some { index = i + 1; at = s.time; faces }
  ) opened.trace.steps in
  if first sealed height <> sent then
    failwith (sprintf "First sends differ from the sealed prediction at %.3f m" height);
  match spill opened with
  | None -> failwith "Open replay ended before the deadline"
  | Some volume -> volume

let first_spill opened =
  match Array.find_opt (fun s -> s.sends <> []) opened.trace.steps with
  | Some s when s.time = 0.65 && List.map (fun x -> x.face) s.sends = [256; 257; 258] ->
      let ml = 1e6 *. List.fold_left (fun total x -> total +. x.volume) 0. s.sends in
      near "First release (mL)" ml 0.807149;
      printf "At %.3f s right lanes 64-66 first send %.6f mL together.\n" s.time ml
  | _ -> failwith "Expected the ordinary outlet to open on three right-wall lanes"

let run water =
  if clock water <> original || escaped water <> 0. then
    failwith "Use the moving hand and hoop preparation at tick 72";
  let starts = List.map (fun (hz, _) -> { original with hz; tick = 3 * hz / 5 }) clocks in
  let jobs =
    List.concat_map (fun c -> [c, Sealed; c, Rim 1.460; c, Rim 1.620]) starts
    @ [delayed, Sealed; odd, Sealed; reversed, Sealed]
  in
  let request (launch, boundary) = release ~launch ~until:(3 * launch.hz / 2) boundary in
  let runs = List.combine jobs (batch water (List.map request jobs)) in
  let result c boundary =
    let r = List.assoc (c, boundary) runs in
    if r.trace.reached <> 1.5 then failwith ("Incomplete release at " ^ name c);
    r
  in
  let sealed c = (result c Sealed).trace in
  printf "From tick 72 at 0.600 s through 1.500 s. Both contacts detached.\n";
  search (sealed original);
  print_newline ();
  printf "  Hz    sealed peak   first >1.620 m   1.460 m spill   1.620 m spill\n";
  List.iter2 (fun c (_, (height, litres, ml)) ->
    let t = sealed c in
    let top = maximum t in
    let volume h = compare_open t h (result c (Rim h)) in
    let low = 1e3 *. volume 1.460 and high = 1e6 *. volume 1.620 in
    near "Peak (m)" top height;
    near "Spill at 1.460 m (L)" low litres;
    near "Spill at 1.620 m (mL)" high ml;
    let date = match first_ring t with
      | Some at -> sprintf "%.6f s" at
      | None -> "absent"
    in
    printf "%4d    %.6f m       %10s     %9.6f L    %9.6f mL\n"
      c.hz top date low high
  ) starts clocks;
  printf "The first sends agree with the sealed tests at both rims on every clock.\n";
  first_spill (result original (Rim 1.460));
  tell_time sealed starts;
  let y = sealed odd and x = sealed reversed in
  if first_ring y <> Some 0.85 || first_ring x <> Some 0.85
      || bell ~until:0.85 y 1.620 <> Yes || bell y 1.636 <> No || bell x 1.636 <> Yes then
    failwith "Expected tick 73 to distinguish the two sweep orders";
  printf "\nStart at tick 73 instead. Both orders cross 1.620 m at 0.850 s.\n";
  printf "At 1.636 m, sweep the short side first (Y) and hear %s. Start along the long side (X) and hear %s.\n"
    (reply (bell y 1.636)) (reply (bell x 1.636))

let prepare_file path =
  match prepare original.tick with
  | Ready water -> save path water
  | Stopped { requested_tick; reached_tick } ->
      failwith (sprintf "Requested tick %d but reached only %d" requested_tick reached_tick)

let temporary ?temp_dir use =
  let path = Filename.temp_file ?temp_dir "excursion-" ".bin" in
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
    prepare_file path;
    use path)

let () =
  let replay path = run (load path) in
  try match Array.to_list Sys.argv with
    | [_] -> temporary replay
    | [_; "--replay"; path] -> replay path
    | [_; "--save"; path] ->
        temporary ~temp_dir:(Filename.dirname path) (fun tmp -> Unix.link tmp path);
        printf "Saved tick 72 in %s\n" path
    | _ -> failwith "Use excursion [--save PATH | --replay PATH]"
  with
  | Failure msg | Invalid_argument msg | Sys_error msg -> eprintf "Excursion failed. %s\n" msg; exit 1
  | Unix.Unix_error (err, _, path) ->
      eprintf "Excursion failed at %s. %s\n" path (Unix.error_message err); exit 1
