type layer = Upper | Lower
type disk = { x : float; y : float; radius : float; layer : layer }
type dose =
  | Drop of { disk : disk; tick : int; mg : float }
  | Pour of { disk : disk; from : float; until : float; rate : float }

type axis = X | Y
type curtain = { axis : axis; line : int; start : int; stop : int }
type gate = { face : int; above : float; open_height : float }
type selection = { faces : int list; after : float; until : float }

type plan = {
  doses : dose list;
  curtain : curtain option;
  gate : gate option;
  settings : (float * float) list option;
  trace : selection option;
}

let plan ?(doses=[]) ?curtain ?gate ?settings ?trace () =
  if gate <> None && settings <> None then invalid_arg "Choose a live or recorded gate";
  { doses; curtain; gate; settings; trace }

type direction = { plus : float; minus : float; dye_plus : float; dye_minus : float }
type crossing = { upper : direction; lower : direction; counterflow : bool }
type reading = {
  time : float;
  crest : float;
  concentration : float option;
  crossing : crossing option;
  recovered : float list;
}

type report = {
  plan : plan;
  initial : float;
  offered : float;
  delivered : float;
  retained : float;
  remaining : float;
  escaped : float;
  residual : float;
  horizontal : float;
  exchange : float;
  refill : float;
  readings : reading array;
  weights : float array option;
}

let settings report =
  Array.to_list (Array.map (fun r -> r.time, r.crest) report.readings)

(* Keys and labels are fixed. Round-trip all scalar inputs to binary64. *)
let encode p =
  let open Printf in
  let number v =
    if not (Float.is_finite v) then invalid_arg "Nonfinite bottle parameter";
    sprintf "%.17g" v
  in
  let disk d =
    sprintf {|{"x":%s,"y":%s,"radius":%s,"layer":"%s"|} (number d.x)
      (number d.y) (number d.radius) (if d.layer = Upper then "upper" else "lower")
  in
  let dose = function
    | Drop {disk=d; tick; mg} ->
        sprintf {|%s,"tick":%d,"mg":%s}|} (disk d) tick (number mg)
    | Pour {disk=d; from; until; rate} ->
        sprintf {|%s,"from":%s,"until":%s,"rate":%s}|}
          (disk d) (number from) (number until) (number rate)
  in
  let list f xs = "[" ^ String.concat "," (List.map f xs) ^ "]" in
  let optional f = function None -> "" | Some x -> "," ^ f x in
  let curtain c =
    sprintf {|"curtain":{"axis":"%s","line":%d,"start":%d,"end":%d}|}
      (if c.axis = X then "x" else "y") c.line c.start c.stop
  in
  let gate g =
    sprintf {|"gate":{"face":%d,"above":%s,"open":%s}|}
      g.face (number g.above) (number g.open_height)
  in
  let settings xs =
    let pair (t, h) = sprintf "[%s,%s]" (number t)
      (if h = infinity then "null" else number h) in
    {|"settings":|} ^ list pair xs
  in
  let trace s =
    sprintf {|"trace":{"faces":%s,"after":%s,"until":%s}|}
      (list string_of_int s.faces) (number s.after) (number s.until)
  in
  {|{"doses":|} ^ list dose p.doses ^ optional curtain p.curtain ^
  optional gate p.gate ^ optional settings p.settings ^ optional trace p.trace ^ "}"

let read ic (trace : Instrument.trace) plan =
  let next () = Int64.float_of_bits (String.get_int64_le (really_input_string ic 8) 0) in
  let amount () =
    let x = next () in
    if not (Float.is_finite x && x >= 0.) then failwith "Invalid bottle reading";
    x
  in
  let initial = amount () in
  let offered = amount () in
  let delivered = amount () in
  let retained = amount () in
  let remaining = amount () in
  let escaped = amount () in
  let residual = next () in
  let horizontal = amount () in
  let exchange = amount () in
  let refill = amount () in
  if offered -. delivered <> retained ||
     initial +. delivered -. escaped -. remaining <> residual ||
     abs_float residual > 1e-10 *. (initial +. delivered) then
    failwith "Inconsistent dye inventory";
  let direction () =
    let plus = amount () in
    let minus = amount () in
    let dye_plus = amount () in
    let dye_minus = amount () in
    { plus; minus; dye_plus; dye_minus }
  in
  let total = ref 0. in
  let readings = Array.map (fun (s : Instrument.step) ->
    let crest = next () in
    if not (crest >= 0.) then failwith "Invalid gate setting";
    let concentration = Option.map (fun _ -> amount ()) plan.gate in
    let crossing = Option.map (fun _ ->
      let upper = direction () in
      let lower = direction () in
      let counterflow = match next () with
        | 1. -> true | 0. -> false | _ -> failwith "Invalid curtain reading"
      in
      { upper; lower; counterflow }
    ) plan.curtain in
    let recovered = List.map (fun _ ->
      let x = amount () in total := !total +. x; x
    ) s.sends in
    { time = s.time; crest; concentration; crossing; recovered }
  ) trace.steps in
  if !total <> escaped then failwith "Recovered masses disagree with cumulative loss";
  let weights = match plan.trace with
    | Some s when s.until <= trace.reached ->
        Some (Array.init (2 * 192 * 96) (fun _ ->
          let w = amount () in
          if w > 1. then failwith "Invalid source fraction";
          w))
    | _ -> None
  in
  { plan; initial; offered; delivered; retained; remaining; escaped; residual;
    horizontal; exchange; refill; readings; weights }
