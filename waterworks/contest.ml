(* Freeboard's own hand and hoop read the current water once per contact.
   The two-layer run also asks for an independent JointSlabs trial. *)
open Waterworks
open Printf
module B = Basin

let nx = 192 and ny = 96 and dx = 10. /. 192.
let size = nx*ny and area = dx *. dx and faces = 2*(nx+ny)
let first_lane = [|0; nx; nx+ny; 2*nx+ny|]
let rest = 1.12 and crest = 1.46 and dt = 1. /. 120.
let branch = 72 and choice = 84
let cell p k = B.cell p (k mod nx) (k / nx)

let near ?(eps=2e-11) name a b =
  if not (abs_float (a -. b) <= eps) then
    failwith (sprintf "%s expected %.16g, got %.16g" name a b)

let ticks = ref 180 and subdivisions = ref 2 and layers = ref 2
let skip = ref false and detach = ref false and refit = ref false and upper = ref false
let rim_dose = ref false and near_dose = ref false and exchange = ref false
let paired = ref false and check_paired = ref false
let profile = ref false
let contact_time = ref 0. and step_time = ref 0. and observer_time = ref 0.

let start () = if !profile then Unix.gettimeofday () else 0.
let charge counter from =
  if !profile then counter := !counter +. (Unix.gettimeofday () -. from)

let options () =
  Arg.parse [
    "--ticks", Arg.Set_int ticks, "N contact ticks at 120 Hz (default 180)";
    "--subdivisions", Arg.Set_int subdivisions, "N water intervals per contact (default 2)";
    "--layers", Arg.Set_int layers, "N equal slabs (even, default 2 checks JointSlabs)";
    "--paired", Arg.Set paired, " Share damping factors between velocities in one column";
    "--check-paired", Arg.Set check_paired, " Check both damping paths after every step";
    "--profile", Arg.Set profile, " Report elapsed time by stage to stderr";
    "--skip", Arg.Set skip, " Skip the first hand push at tick 84";
    "--detach", Arg.Set detach, " Detach the hoop from tick 84";
    "--rim-dose", Arg.Set rim_dose, " Mark the upper half beside right face 259 at tick 72";
    "--near-dose", Arg.Set near_dose, " Mark the upper half beside near face 460 at tick 72";
    "--exchange", Arg.Set exchange, " Swap the first two velocity pairs of each half once at tick 72";
    "--refit", Arg.Set refit, " Refit velocities after each accepted water step";
    "--upper", Arg.Set upper, " Drain all upper slabs equally instead of skimming the surface"
  ] (fun s -> raise (Arg.Bad ("Unexpected argument " ^ s))) "contest.exe [options]";
  if !rim_dose && !near_dose then invalid_arg "Choose only one of --rim-dose and --near-dose";
  if !paired && !check_paired then invalid_arg "Choose only one of --paired and --check-paired";
  if !profile && !check_paired then invalid_arg "Profile the independent trials";
  if !exchange && (!layers < 4 || !refit) then
    invalid_arg "--exchange requires at least four slabs and excludes --refit";
  let safe = 9_007_199_254_740_991 in
  if !ticks < 0 || !subdivisions < 1 || !subdivisions > safe || !ticks > safe / !subdivisions
     || !layers < 2 || !layers mod 2 <> 0 then
    invalid_arg "Use whole contact ticks, positive subdivisions and a positive even layer count"

(* Binary64 LE throughout. Close both pipes on a failed check too, since
   the worker can be waiting either for water or for room to send. *)
let worker run =
  let root = Option.value (Sys.getenv_opt "DUNE_SOURCEROOT") ~default:"." in
  let file = List.find Sys.file_exists
    [Filename.concat root "contest.js"; "waterworks/contest.js"; "contest.js"] in
  let flag on s = if on then [s] else [] in
  let args = Array.of_list (["deno"; "run"; "--cached-only"; "--no-config"; file; "--worker";
      "--ticks"; string_of_int !ticks; "--subdivisions"; string_of_int !subdivisions]
    @ flag !skip "--skip" @ flag !detach "--detach"
    @ flag !rim_dose "--rim-dose" @ flag !near_dose "--near-dose"
    @ flag (!layers = 2) "--reference") in
  Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
  let ic, oc = Unix.open_process_args "deno" args in
  let read () =
    let answer = run ic oc in
    close_out oc;
    if In_channel.input_char ic <> None then failwith "Unexpected data after contest";
    answer
  in
  match read () with
  | answer ->
      if Unix.close_process (ic, oc) <> Unix.WEXITED 0 then failwith "Contest worker failed";
      answer
  | exception e -> ignore (Unix.close_process (ic, oc)); raise e

let take ic n =
  let s = really_input_string ic (8*n) in
  Array.init n (fun i -> Int64.float_of_bits (String.get_int64_le s (8*i)))

(* Fields in order h, mx, my, sx, sy. The hand sees only the two
   half means, even in runs with many slabs. *)
let moments p data =
  let put i x = Bytes.set_int64_le data (8*i) (Int64.bits_of_float x) in
  for k = 0 to size-1 do
    let c = cell p k in
    let m,s = Column.moments (B.column p) c.u and q,r = Column.moments (B.column p) c.v in
    put k c.h;
    put (size+k) (c.h *. m); put (2*size+k) (c.h *. q);
    put (3*size+k) (c.h *. s); put (4*size+k) (c.h *. r)
  done

(* Swap the first two terms so even the floating-point half sums
   agree. A fused multiply-add can still round a second moment differently. *)
let exchange_pairs p data =
  let before = Bytes.create (Bytes.length data) and peak = ref 0. in
  moments p before;
  let half = !layers/2 in
  let check = Array.iter2 (fun x y ->
    near ~eps:2e-14 "Exchange second moment" x y;
    peak := max !peak (abs_float (x -. y))) in
  for k = 0 to size-1 do
    let c = cell p k in
    if Array.exists ((<>) 0.) c.dye then failwith "Exchange requires clear water";
    let second first count =
      let xx = ref 0. and xy = ref 0. and yy = ref 0. in
      for i = first to first+count-1 do
        let u = c.u.(i) and v = c.v.(i) in
        xx := !xx +. u *. u; xy := !xy +. u *. v; yy := !yy +. v *. v
      done;
      [|!xx /. float count; !xy /. float count; !yy /. float count|]
    in
    let swap i =
      let old = second i half in
      let u = c.u.(i) and v = c.v.(i) in
      c.u.(i) <- c.u.(i+1); c.v.(i) <- c.v.(i+1);
      c.u.(i+1) <- u; c.v.(i+1) <- v;
      check old (second i half)
    in
    let old = second 0 !layers in
    swap 0; swap half;
    check old (second 0 !layers)
  done;
  moments p data;
  if not (Bytes.equal before data) then failwith "Exchange changed contact fields";
  sprintf "Tick %d exchanged pairs. Contact fields identical, peak second moment gap %.3g m^2/s^2.\n"
    branch !peak

(* Add the same recorded increments to every slab of a half. Keep
   repeated visits to a cell in order. Measure the work directly
   from the affected slabs, including their unresolved velocities. *)
let contact ic oc p data =
  moments p data;
  output_bytes oc data;
  flush oc;
  let row = take ic 4 in
  if not (Float.is_integer row.(0) && row.(0) >= 0. && row.(0) <= float (Sys.max_array_length/5))
  then failwith "Invalid impact count";
  let count = int_of_float row.(0) in
  let pushes = take ic (5*count) in
  row,pushes

let apply p work (row,pushes) =
  let energy c = Column.energy (B.column p) c.B.u +. Column.energy (B.column p) c.v in
  for i = 0 to Array.length pushes / 5 - 1 do
    let k = 5*i in
    let index = pushes.(k) in
    if not (Float.is_integer index && index >= 0. && index < float size)
    then failwith "Invalid impact cell";
    let c = cell p (int_of_float index) in
    let before = energy c in
    for s = 0 to !layers-1 do
      let sign = if s < !layers/2 then 1. else -1. in
      c.u.(s) <- c.u.(s) +. (pushes.(k+1) +. sign *. pushes.(k+3)) /. c.h;
      c.v.(s) <- c.v.(s) +. (pushes.(k+2) +. sign *. pushes.(k+4)) /. c.h
    done;
    work := !work +. area *. c.h *. (energy c -. before)
  done;
  near "Signed work of all contacts" (row.(1) +. row.(2)) !work;
  row.(1),row.(2),row.(3)

(* One worker supplies both pools with the same ordered contacts. Check
   the water before it can affect the next contact. This test is separate
   from the tolerant comparison with JointSlabs. *)
let compare_step index p q (a : B.report) (b : B.report) sends other =
  let mismatch name i j =
    failwith (sprintf "Paired damping differs at step %d, %s [%d,%d]" index name i j)
  in
  let check name i j x y =
    if not (Float.is_finite x) || Int64.bits_of_float x <> Int64.bits_of_float y
    then mismatch name i j
  in
  check "dt" 0 0 a.dt b.dt;
  check "wall x" 0 0 a.wall_x b.wall_x;
  check "wall y" 0 0 a.wall_y b.wall_y;
  check "moment" 0 0 a.wall_moment b.wall_moment;
  check "damping" 0 0 a.mix_energy b.mix_energy;
  check "refit" 0 0 a.refit_energy b.refit_energy;
  if List.length sends <> List.length other then mismatch "spill count" 0 0;
  List.iter2 (fun (x : B.spill) (y : B.spill) ->
    if x.side <> y.side || x.lane <> y.lane then mismatch "spill address" x.side x.lane;
    check "spill volume" x.side x.lane x.volume_out y.volume_out;
    check "spill dye" x.side x.lane x.mg_out y.mg_out
  ) sends other;
  for k = 0 to size-1 do
    let c = cell p k and d = cell q k in
    check "depth" k 0 c.h d.h;
    for s = 0 to !layers-1 do
      check "u" k s c.u.(s) d.u.(s);
      check "v" k s c.v.(s) d.v.(s);
      check "dye" k s c.dye.(s) d.dye.(s)
    done
  done

(* On the first spill the second pool still holds the common input.
   Replay it once with each kernel, down to individual remap pieces. *)
let replay ~mixing ~withdrawal ~limit index q p step sends =
  let heads = Array.make size nan and pieces = Queue.create () in
  let save i j h = heads.(j*nx+i) <- h in
  let seen = ref 0 in
  let check i j h =
    if j*nx+i <> !seen || Int64.bits_of_float heads.(!seen) <> Int64.bits_of_float h
    then failwith "Different pre-discharge depths";
    incr seen
  in
  let compare_piece (x : B.slice) =
    let y : B.slice = Queue.take pieces in
    let equal a b = Int64.bits_of_float a = Int64.bits_of_float b in
    if x.col <> y.col || x.row <> y.row || x.donor <> y.donor || x.recipient <> y.recipient ||
       not (equal x.thickness y.thickness && equal x.velocity_x y.velocity_x &&
            equal x.velocity_y y.velocity_y && equal x.dye_mg y.dye_mg)
    then failwith "Different ordered remap pieces"
  in
  let repeat paired surface overlap =
    let pool = B.copy q and other = ref [] in
    let trial = B.step ~limit ~crest ~mixing ~withdrawal ~refit:!refit ~paired ~surface ~overlap
      ~send:(fun s -> other := s :: !other) pool in
    compare_step index p pool step trial sends !other
  in
  repeat false save (fun x -> Queue.add x pieces);
  let count = Queue.length pieces in
  repeat true check compare_piece;
  if !seen <> size || not (Queue.is_empty pieces && Array.for_all Float.is_finite heads)
  then failwith "Incomplete spill replay";
  printf "Step %d replayed with %d pre-discharge depths and %d ordered remap pieces.\n%!"
    index size count

let reference ic p data summary first exits =
  let expected = take ic 9 in
  (* The trace escaping after tick 84 can be many orders smaller
     than the absolute tolerance used for the one-mg dose. *)
  Array.iteri (fun i name ->
    let eps = if i = 3 then 1e-8 *. expected.(i) else 2e-11 in
    near ~eps ("JointSlabs " ^ name) expected.(i) summary.(i))
    [|"steps"; "first"; "volume"; "dye"; "below"; "minimum"; "hand"; "hoop"; "speed"|];
  Array.iter2 (near "First spill faces") (take ic faces) first;
  Array.iter2 (near "Volume per face") (take ic faces) exits;
  moments p data;
  Array.iteri (fun i name ->
    let field = take ic size in
    Array.iteri (fun k expected ->
      let actual = if i < 5 then Int64.float_of_bits (Bytes.get_int64_le data (8*(i*size+k)))
        else (cell p k).dye.(i-5) in
      near name expected actual) field
  ) [|"h"; "mx"; "my"; "sx"; "sy"; "upper dye"; "lower dye"|]

let run ic oc =
  (* Only the tracer moves earlier. The contact edits stay at tick 84. *)
  let mark = if !rim_dose || !near_dose then branch else choice in
  if take ic 9 <> [|float nx; float ny; dx; rest; crest; dt; float !ticks;
                   float !subdivisions; float mark|] then failwith "Different contest settings";
  let rates = take ic size in
  let dose = take ic size in
  let mixing i j = rates.(j*nx+i) in
  let zeros = Array.make !layers 0. in
  let p = B.make ~nx ~ny ~dx ~layers:!layers (fun _ _ ->
    { h = rest; u = zeros; v = zeros; dye = zeros }) in
  let data = Bytes.create (8*5*size) and work = ref 0. in
  let shadow = if !check_paired then Some (B.copy p) else None in
  let fields = if !check_paired then Bytes.copy data else Bytes.empty in
  let shadow_work = ref 0. in
  let contacts = ref (0.,0.,Float.pi /. 3.) in
  let withdrawal = if !upper then B.Upper else B.Surface in
  let first = Array.make faces 0. and exits = Array.make faces 0. in
  let steps = ref 0 and date = ref (-1.) and escaped = ref 0. and lost = ref 0. in
  let damping = ref 0. and refitting = ref 0. in
  let exchanged = ref "" in
  let minimum = ref rest and interval = dt /. float !subdivisions in
  for tick = 0 to !ticks-1 do
    let prepare pool buffer =
      if tick = branch && !exchange then exchanged := exchange_pairs pool buffer;
      if tick = mark then Array.iteri (fun k mg ->
        Array.fill (cell pool k).dye 0 (!layers/2) (mg /. float (!layers/2))) dose
    in
    prepare p data;
    let from = start () in
    let impacts = contact ic oc p data in
    contacts := apply p work impacts;
    charge contact_time from;
    Option.iter (fun q ->
      prepare q fields;
      moments q fields;
      if not (Bytes.equal fields data) then failwith "Different contact inputs";
      ignore (apply q shadow_work impacts)
    ) shadow;
    for j = 1 to !subdivisions do
      let remaining = ref interval in
      while !remaining > 0. do
        let sends = ref [] in
        let send s = sends := s :: !sends in
        let from = start () in
        let step = B.step ~mixing ~crest ~withdrawal ~send ~refit:!refit
          ~paired:!paired ~limit:!remaining p in
        charge step_time from;
        Option.iter (fun q ->
          if !date < 0. && !sends <> [] then
            replay ~mixing ~withdrawal ~limit:!remaining (!steps+1) q p step !sends;
          let other = ref [] in
          let trial = B.step ~mixing ~crest ~withdrawal ~send:(fun s -> other := s :: !other)
            ~refit:!refit ~paired:true ~limit:!remaining q in
          compare_step (!steps+1) p q step trial !sends !other
        ) shadow;
        if !remaining -. step.dt >= !remaining then failwith "Water clock stalled";
        remaining := !remaining -. step.dt;
        incr steps;
        damping := !damping +. step.mix_energy;
        refitting := !refitting +. step.refit_energy;
        let from = start () in
        let onset = !date < 0. && !sends <> [] in
        if onset then date := float (tick * !subdivisions + j) *. interval -. !remaining;
        List.iter (fun (s : B.spill) ->
          let face = first_lane.(s.side) + s.lane in
          if onset then first.(face) <- 1.;
          exits.(face) <- exits.(face) +. s.volume_out;
          escaped := !escaped +. s.volume_out;
          lost := !lost +. s.mg_out
        ) !sends;
        let totals = B.inventory p in
        minimum := min !minimum totals.min_depth;
        near ~eps:2e-10 "Volume including spill" (rest *. 50.) (totals.volume +. !escaped);
        near "Dye including spill" (if tick < mark then 0. else 1.) (totals.mg +. !lost);
        charge observer_time from
      done
    done
  done;
  let below = ref 0. in
  for k = 0 to size-1 do
    let c = cell p k in
    for s = !layers/2 to !layers-1 do below := !below +. c.dye.(s) done
  done;
  let hand,hoop,omega = !contacts in
  if !layers = 2 then reference ic p data
    [|float !steps; !date; !escaped; !lost; !below; !minimum; hand; hoop; omega|] first exits;
  let lanes = Array.to_list (Array.mapi (fun k x ->
    if x > 0. then Some (string_of_int k) else None) first)
    |> List.filter_map Fun.id |> String.concat "," in
  let onset = if !date < 0. then "none" else sprintf "%.9f s at faces %s" !date lanes in
  let tracer =
    if !ticks <= mark then "No dose yet."
    else sprintf "Tick %d upper dose 1 mg%s." mark
      (if !rim_dose then " beside right face 259" else if !near_dose then " beside near face 460" else "")
  in
  sprintf "Basin %d %s %s, %d contacts, %d Hz water, %d steps%s%s%s\n\
           %s%s\n\
           First spill %s. %.9f L, %.9g µg out, %.9f µg below, %.9f m minimum.\n\
           Work per density (m^5/s^2) hand %+.9f, hoop %+.9f. Hoop %.9f rad/s%s.\n\
           Energy changes per density (m^5/s^2) damping %+.9f, refit %+.9f.\n"
    !layers (if !refit then "refit" else "keep") (if !upper then "upper" else "surface")
    !ticks (120 * !subdivisions) !steps (if !skip then ", skip" else "")
    (if !detach then ", detach" else "") (if !layers = 2 then ", JointSlabs checked" else "")
    !exchanged tracer onset (1000. *. !escaped) (1000. *. !lost) (1000. *. !below) !minimum hand hoop omega
    (if !detach && !ticks > choice then " (frozen)" else "") !damping !refitting

let () =
  options ();
  print_string (worker run);
  if !profile then
    eprintf "seconds  step %.6f  contacts %.6f  observers %.6f\n%!"
      !step_time !contact_time !observer_time;
  if !check_paired then
    print_endline "Paired damping matched every accepted report, ordered exit, depth and slab bit for bit."
