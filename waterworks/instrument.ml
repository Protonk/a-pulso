type send = { face : int; volume : float }
type step = { time : float; dt : float; rim : float array; sends : send list }
type trace = { start : float; requested : float; reached : float; steps : step array }

let count = 2 * (192 + 96)
let all_faces = List.init count Fun.id
(* Face order is far, right, near, left. Each corner cell occurs twice. *)
let corners = [0, 480; 191, 192; 287, 479; 288, 575]
let valid_face f = 0 <= f && f < count
let positive x = Float.is_finite x && x > 0.

let validate t =
  if not (0. <= t.start && t.start <= t.reached && t.reached <= t.requested
          && Float.is_finite t.requested) then
    invalid_arg "Invalid trace dates";
  let previous = ref t.start and sent = Array.make count (-1) in
  Array.iteri (fun i s ->
    (* The worker dates the last step of a tick by dividing the integer
       tick by its rate. Allow roundoff here, never in a bell comparison. *)
    if not (positive s.dt && Float.is_finite s.time && !previous < s.time
            && abs_float (s.time -. !previous -. s.dt) <= 8. *. Float.epsilon *. s.time)
    then invalid_arg "Invalid accepted step or gap in the record";
    if Array.length s.rim <> count || not (Array.for_all positive s.rim) then
      invalid_arg "Expected 576 positive wall depths";
    List.iter (fun (a, b) ->
      if s.rim.(a) <> s.rim.(b) then invalid_arg "Conflicting corner depths"
    ) corners;
    List.iter (fun { face; volume } ->
      if not (valid_face face && positive volume) then invalid_arg "Invalid discharge";
      if sent.(face) = i then invalid_arg "Duplicate discharge at one face";
      sent.(face) <- i
    ) s.sends;
    previous := s.time
  ) t.steps;
  if !previous <> t.reached then invalid_arg "Record does not end at the reported date"

type verdict = Yes | No | Unknown
type hit = { index : int; at : float; faces : int list }
type peak = { height : float; hits : hit list }

let window t after until faces =
  validate t;
  let start = Option.value after ~default:t.start in
  let stop = Option.value until ~default:t.requested in
  if not (t.start <= start && start <= stop && stop <= t.requested) then
    invalid_arg "Listening window outside the requested run";
  let selected = match faces with
    | None -> all_faces
    | Some fs when fs <> [] && List.for_all valid_face fs -> List.sort_uniq Int.compare fs
    | Some _ -> invalid_arg "Choose at least one face from 0 to 575"
  in
  (fun s -> start < s.time && s.time <= stop), selected

let first ?after ?until ?faces t setting =
  if not (Float.is_finite setting) then invalid_arg "Expected a finite bell setting";
  let eligible, selected = window t after until faces in
  Array.find_mapi (fun i s ->
    if not (eligible s) then None else
    match List.filter (fun f -> s.rim.(f) > setting) selected with
    | [] -> None
    | faces -> Some { index = i + 1; at = s.time; faces }
  ) t.steps

let bell ?after ?until ?faces t setting =
  match first ?after ?until ?faces t setting with
  | Some _ -> Yes
  | None when t.reached >= Option.value until ~default:t.requested -> No
  | None -> Unknown

let peak ?after ?until ?faces t =
  let eligible, selected = window t after until faces in
  let height = ref neg_infinity and hits = ref [] in
  Array.iteri (fun i s ->
    if eligible s then (
      let top = List.fold_left (fun m f -> max m s.rim.(f)) neg_infinity selected in
      if top > !height then (height := top; hits := []);
      if top = !height then (
        let faces = List.filter (fun f -> s.rim.(f) = top) selected in
        hits := { index = i + 1; at = s.time; faces } :: !hits
      )
    )
  ) t.steps;
  match !hits with
  | [] -> None
  | hits -> Some { height = !height; hits = List.rev hits }

let bisect ?(width = 0.001) ~low ~high listen =
  if not (positive width && Float.is_finite low && Float.is_finite high && low < high)
  then invalid_arg "Invalid bisection bounds or width";
  let rec narrow a b =
    if b -. a < width then Some (a, b) else
    let mid = 0.5 *. a +. 0.5 *. b in
    if mid <= a || b <= mid then None else
    match listen mid with
    | Yes -> narrow mid b
    | No -> narrow a mid
    | Unknown -> None
  in
  if listen low = Yes && listen high = No then narrow low high else None

type ('r, 'a) evidence =
  | Table of ('r * 'a) list
  | Conflict of string * string

(* A contradictory retry is a bad recording. A conflict needs two valid
   histories. Check both submissions for every requested history first. *)
let recorded ~histories ~readings ~answers =
  let get name rows h =
    match List.assoc_opt h rows with
    | None -> invalid_arg ("Missing " ^ name ^ " for " ^ h)
    | Some x ->
        if List.exists (fun (k, y) -> k = h && x <> y) rows then
          invalid_arg ("Inconsistent " ^ name ^ " for " ^ h);
        x
  in
  List.map (fun h -> h, (get "reading" readings h, get "answer" answers h)) histories

let recover ~histories ~readings ~answers =
  let rec visit seen = function
    | [] -> Table (List.rev_map snd seen)
    | ((h, (r, a)) as row) :: rest ->
        match List.find_opt (fun (_, (key, _)) -> key = r) seen with
        | None -> visit (row :: seen) rest
        | Some (k, (_, b)) -> if a = b then visit seen rest else Conflict (k, h)
  in
  visit [] (recorded ~histories ~readings ~answers)

let check ~histories ~readings ~answers evidence =
  let rows = recorded ~histories ~readings ~answers in
  match evidence with
  | Conflict (h, k) ->
      (match List.assoc_opt h rows, List.assoc_opt k rows with
       | Some (r, a), Some (s, b) -> r = s && a <> b
       | _ -> false)
  | Table table ->
      let rec unique = function
        | [] -> true
        | (r, _) :: rest -> not (List.mem_assoc r rest) && unique rest
      in
      unique table
      && List.for_all (fun (_, (r, a)) -> List.assoc_opt r table = Some a) rows
      && List.for_all (fun row -> List.exists (fun (_, x) -> x = row) rows) table
