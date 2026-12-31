type sweep = X | Y
type clock = { tick : int; hz : int; first : sweep }
type water = { raw : string; clock : clock; escaped : float }
let clock w = w.clock
let escaped w = w.escaped

(* WWPOOL01, source revision, grid, clock and escaped volume, followed
   by h, mx, my, sx, sy. All numbers on the wire are binary64 LE. *)
let nx, ny = 192, 96
let face_count = 2 * (nx + ny)
let header = 40 + 8 * 7
let snapshot_bytes = header + 8 * 5 * nx * ny
let marked_bytes = snapshot_bytes + 8 * (5 + 2 * nx * ny)
let number bytes offset = Int64.float_of_bits (String.get_int64_le bytes offset)
let marked w = String.length w.raw = marked_bytes
let masses w =
  if not (marked w) then None else
  Some (Array.init (2 * nx * ny) (fun i -> number w.raw (snapshot_bytes + 40 + 8 * i)))

let same_water a b =
  String.sub a.raw 8 (snapshot_bytes - 8) = String.sub b.raw 8 (snapshot_bytes - 8)
let max_tick = 9_007_199_254_740_991
let count n = 0 <= n && n <= max_tick
let revision w =
  String.concat "" (List.init 32 (fun i -> Printf.sprintf "%02x" (Char.code w.raw.[8 + i])))

let integer x =
  if not (Float.is_integer x && x >= 0. && x <= float max_tick) then
    invalid_arg "Expected a nonnegative whole number";
  int_of_float x

let read_water ic =
  let magic = really_input_string ic 8 in
  let length = match magic with
    | "WWPOOL01" -> snapshot_bytes
    | "WWDYE001" -> marked_bytes
    | _ -> invalid_arg "Unknown water format"
  in
  let raw = magic ^ really_input_string ic (length - 8) in
  let field i = number raw (40 + 8 * i) in
  if field 0 <> float nx || field 1 <> float ny || field 2 <> 10. /. float nx
  then invalid_arg "Unknown water format or grid";
  let tick = integer (field 3) and hz = integer (field 4) in
  let first = match integer (field 5) with
    | 0 -> Y | 1 -> X | _ -> invalid_arg "Unknown sweep order"
  in
  let escaped = field 6 in
  if hz < 120 || not (Float.is_finite escaped && escaped >= 0.) then
    invalid_arg "Invalid water clock or inventory";
  { raw; clock = { tick; hz; first }; escaped }

let save path w = Out_channel.with_open_bin path (fun oc -> output_string oc w.raw)

let check_gate w =
  let field i = number w.raw (snapshot_bytes + 8 * i) in
  let face, above, opened, closed, next = field 0, field 1, field 2, field 3, field 4 in
  let valid = if face = -1. then
      above = 0. && opened = 0. && closed = 0. && next = 0.
    else
      integer face < face_count && Float.is_finite above && above >= 0. &&
      Float.is_finite opened && opened >= 0. && closed >= 0. &&
      (next = opened || next = closed)
  in
  if not valid then invalid_arg "Invalid saved gate"

let load path =
  In_channel.with_open_bin path (fun ic ->
    let w = try read_water ic with End_of_file -> invalid_arg "Truncated snapshot" in
    if In_channel.input_char ic <> None then invalid_arg "Unexpected trailing data";
    if marked w then check_gate w;
    Option.iter (Array.iter (fun x ->
      if not (Float.is_finite x && x >= 0.) then invalid_arg "Invalid saved dye")) (masses w);
    for i = 0 to 5 * nx * ny - 1 do
      let x = number w.raw (header + 8 * i) in
      if not (Float.is_finite x) || (i < nx * ny && x <= 0.) then
        invalid_arg "Invalid field in saved water"
    done;
    w)

let worker_path () =
  match Sys.getenv_opt "WATERWORKS_WORKER" with
  | Some file -> Unix.realpath file
  | None ->
      let root = Option.value (Sys.getenv_opt "DUNE_SOURCEROOT") ~default:"." in
      match List.find_opt Sys.file_exists
        [Filename.concat root "worker.js"; "waterworks/worker.js"; "worker.js"] with
      | Some file -> Unix.realpath file
      | None -> failwith "Run from waterworks/ or set WATERWORKS_WORKER to worker.js"

(* The child consumes the whole request before emitting any results. *)
let worker cmd input decode =
  let file = worker_path () in
  let dir = Filename.dirname file in
  let site = Filename.concat (Filename.dirname dir) "site" in
  let argv = Array.of_list (["deno"; "run"; "--no-config"; "--cached-only";
    "--allow-read=" ^ dir ^ "," ^ site; file] @ cmd) in
  let ic, oc = Unix.open_process_args "deno" argv in
  let read () =
    output_string oc input;
    close_out oc;
    let result = decode ic in
    if In_channel.input_char ic <> None then failwith "Unexpected trailing data";
    result
  in
  match read () with
  | result ->
      if Unix.close_process (ic, oc) <> Unix.WEXITED 0 then
        failwith "Waterworks worker failed";
      result
  | exception exn ->
      ignore (Unix.close_process (ic, oc));
      match exn with
      | End_of_file -> failwith "Waterworks worker did not return a complete result"
      | _ -> raise exn

type preparation =
  | Ready of water
  | Stopped of { requested_tick : int; reached_tick : int }

let prepare ?budget tick =
  let limit = Option.value budget ~default:tick in
  if not (count tick && count limit) then invalid_arg "Invalid preparation tick or budget";
  let w = worker ["prepare"; string_of_int tick; string_of_int limit] "" read_water in
  if w.clock.tick <> min tick limit || w.clock.hz <> 120 then
    failwith "Unexpected preparation clock";
  if w.clock.tick = tick then Ready w
  else Stopped { requested_tick = tick; reached_tick = w.clock.tick }

let counterflow () = worker ["counterflow"] "" read_water

type boundary = Sealed | Rim of float
type request = {
  launch : clock option;
  budget : int option;
  until : int;
  boundary : boundary;
  bottle : Bottle.plan option;
}

let release ?launch ?budget ?bottle ~until boundary =
  (match boundary with
   | Rim h when not (Float.is_finite h && h >= 0.) -> invalid_arg "Invalid rim"
   | _ -> ());
  { launch; budget; until; boundary; bottle }

type run = {
  initial : water;
  launch : clock;
  boundary : boundary;
  final : water;
  trace : Instrument.trace;
  dye : Bottle.report option;
}

let sum_sends initial steps =
  let open Instrument in
  Array.fold_left (fun v step ->
    List.fold_left (fun v s -> v +. s.volume) v step.sends) initial steps

let spill run =
  if run.trace.reached < run.trace.requested then None
  else Some (sum_sends 0. run.trace.steps)

let curtain_bell ?after ?until run layer direction litres =
  let readings = match run.dye with
    | Some report when report.plan.curtain <> None -> report.readings
    | _ -> invalid_arg "A curtain must be present during the run"
  in
  let start = Option.value after ~default:run.trace.start in
  let stop = Option.value until ~default:run.trace.requested in
  if not (run.trace.start <= start && start <= stop && stop <= run.trace.requested
          && Float.is_finite litres && litres >= 0.) then
    invalid_arg "Invalid curtain interval or threshold";
  let total = Array.fold_left (fun v (r : Bottle.reading) ->
    if start < r.time && r.time <= stop then (
      let c = Option.get r.crossing in
      let flow = match layer with Bottle.Upper -> c.upper | Lower -> c.lower in
      v +. (match direction with `Plus -> flow.plus | `Minus -> flow.minus)
    ) else v
  ) 0. readings in
  if total > litres then Instrument.Yes
  else if run.trace.reached >= stop then Instrument.No
  else Instrument.Unknown

let read_count ic = integer (number (really_input_string ic 8) 0)

let read_step ic =
  let row = really_input_string ic ((face_count + 2) * 8) in
  let rim = Array.init face_count (fun i -> number row (16 + i * 8)) in
  let count = read_count ic in
  if count > face_count then failwith "Too many outlet sends";
  let sends = List.init count (fun _ ->
    let data = really_input_string ic 16 in
    Instrument.{ face = integer (number data 0); volume = number data 8 })
  in
  Instrument.{ time = number row 0; dt = number row 8; rim; sends }

let date clock = float clock.tick /. float clock.hz

let batch water requests =
  let plan (r : request) =
    let c = Option.value r.launch ~default:water.clock in
    let limit = Option.value r.budget ~default:(r.until - c.tick) in
    if not (count c.hz && c.hz >= 120 && count c.tick && count r.until
            && r.until >= c.tick && count limit) then
      invalid_arg "Invalid release clock, deadline or budget";
    let ticks = min limit (r.until - c.tick) in
    let stop = c.tick + ticks in
    let requested = float r.until /. float c.hz in
    (* Never mistake a partial run for a complete one when two dates
       coincide after conversion to floating point seconds. *)
    if stop < r.until && float stop /. float c.hz >= requested then
      invalid_arg "The water clock cannot distinguish the deadline";
    let crest = match r.boundary with
      | Sealed -> "null" | Rim h -> Printf.sprintf "%.17g" h
    in
    let plan = match r.bottle with
      | None when marked water -> invalid_arg "Resume marked water with a bottle plan"
      | None -> "null"
      | Some b -> Bottle.encode b
    in
    let args = Printf.sprintf
      {|{"start":%d,"hz":%d,"xFirst":%b,"end":%d,"budget":%d,"crest":%s,"bottle":%s}|}
      c.tick c.hz (c.first = X) r.until limit crest plan in
    let read ic =
      let final = read_water ic in
      let first = if ticks mod 2 = 0 then c.first else if c.first = X then Y else X in
      if final.clock <> { c with tick = stop; first }
          || revision final <> revision water then failwith "Mismatched release result";
      let steps = Array.init (read_count ic) (fun _ -> read_step ic) in
      let trace = Instrument.{ start = date c; requested; reached = date final.clock; steps } in
      Instrument.validate trace;
      if sum_sends water.escaped steps <> final.escaped then
        failwith "Recorded sends disagree with escaped volume";
      if marked final <> Option.is_some r.bottle then failwith "Unexpected bottle state";
      let dye = Option.map (Bottle.read ic trace) r.bottle in
      { initial = water; launch = c; boundary = r.boundary; trace; final; dye }
    in
    args, read
  in
  let args, readers = List.split (List.map plan requests) in
  if requests = [] then [] else
    (* Recorded settings can easily exceed the host's command line limit. *)
    let input = water.raw ^ "[" ^ String.concat "," args ^ "]" in
    worker ["run"] input (fun ic -> List.map (fun read -> read ic) readers)
