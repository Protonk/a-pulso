open Waterworks
open Stripe

let near tolerance x y =
  if not (abs_float (x -. y) <= tolerance) then failwith (Printf.sprintf "%.13g vs %.13g" x y)

let cases = [P,"++-+++-++"; Q,"+-+++++-+"; R,"+++-+-+++"]
let sign c = if c = '+' then 1 else -1
let scheduled = [4;9]

(* Move every half-strip separately, including across the periodic seam.
   Test the two compressed records wherever they supply a reading. *)
let () =
  List.iter (fun (p,slots) ->
    let records = List.map (fun cuts -> cuts,capture ~cuts p)
      [equal 1; equal 2; equal 3; equal 9; equal 18; scheduled] in
    for steps = 0 to 288 do
      let rows = Array.make 8 0 in
      for i = 0 to 17 do
        let j = (17-i+steps)/18 mod 8 in
        rows.(j) <- rows.(j) + sign slots.[i/2]
      done;
      let sum = ref 0 in
      Array.iteri (fun j a -> sum := !sum + (if j mod 2 = 0 then a else -a)) rows;
      let exact = { rows18 = rows; a72 = !sum/2 } in
      List.iter (fun (cuts,record) ->
        let known = List.mem (steps mod 18) (0::cuts) in
        assert (translate record ~steps = if known then Some exact else None)
      ) records;
      let measured = reference (Bumps p) ~hz:180 ~ticks:(steps*50) in
      Array.iteri (fun j a -> near 1e-14 (float a /. 18.) measured.rows.(j)) rows;
      near 1e-14 (float exact.a72 /. 72.) measured.a
    done
  ) cases;
  List.iter (fun ticks ->
    let reading p = (reference (Bumps p) ~hz:20 ~ticks).a in
    assert (reading P > 0. && reading R < 0.)
  ) [33;34];
  List.iter (fun (launch,period) ->
    let at ticks = reference launch ~hz:20 ~ticks in
    assert (at max_int = at (max_int mod period))
  ) [Sine,200; Visible,200; Bumps R,800]

(* Tied scheduled readings include two genuine zeros. The missing
   reading between them must not be decoded as another zero. *)
let () =
  let histories = ["P";"Q";"R"] in
  let column f = List.map2 (fun name (p,_) -> name,f p) histories cases in
  let read cuts p steps =
    Option.map (fun r -> r.a72) (translate (capture ~cuts p) ~steps)
  in
  let readings = column (fun p -> List.map (read scheduled p) [4;6;9;27]) in
  assert (List.assoc "P" readings = [Some 1; None; Some 0; Some 0]);
  let answers = column (fun p -> Option.get (read (equal 18) p 6) < 0) in
  let valid = Instrument.check ~histories ~readings ~answers in
  assert (valid (Instrument.Conflict ("P","R")));
  assert (not (valid (Instrument.Conflict ("P","Q"))));
  let thirds = column (fun p -> totals (capture ~cuts:(equal 3) p)) in
  assert (Instrument.check ~histories ~readings:thirds ~answers
    (Instrument.Table [([2;6;2],false); ([6;-2;6],true)]))

let balanced launch reading =
  let target = match launch with Sine | Visible -> 0. | Bumps _ -> 5. /. 9. in
  near 1e-12 (Array.fold_left (+.) 0. reading.rows) target

(* Independently solve the alternating mode and compare the row
   calculation at fixed dates as the time step is halved. *)
let () =
  List.iter (fun hz ->
    List.iter (fun flux ->
      List.iter (fun launch ->
        let run rule ticks = advance rule flux launch ~hz ~ticks in
        assert (run Keep 1 = run Rebuild 1);
        List.iter (fun ticks ->
          List.iter (fun rule ->
            let result = run rule ticks in
            balanced launch result;
            near 3e-8 result.a (mode rule flux launch ~hz ~ticks)
          ) [Keep; Rebuild]
        ) [0; 5*hz/2; 15*hz/2]
      ) [Sine; Visible; Bumps P];
      List.iter (fun rule ->
        let run p = advance rule flux (Bumps p) ~hz ~ticks:(5*hz/2) in
        assert (run P = run Q && run P = run R)
      ) [Keep; Rebuild; Half_rows]
    ) [Upwind; Diffusive];
    List.iter (fun ticks ->
      near 1e-8 (advance Half_rows Upwind Sine ~hz ~ticks).a
        (mode Half_rows Upwind Sine ~hz ~ticks)
    ) [5*hz/2; 15*hz/2]
  ) [20;40];
  let end_value rule flux = (advance rule flux Sine ~hz:20 ~ticks:150).a in
  assert (end_value Keep Upwind > 0. && end_value Keep Diffusive < 0.);
  assert (end_value Rebuild Upwind < 0.)

(* At nine cells per row the launch values are the nine signs.
   Each upwind step shifts a fraction 1/100 by one cell. Compare
   the conservative update to the binomial law for total shifts. *)
let expected slots ticks =
  let weight = ref (0.99 ** float ticks) and value = ref 0. in
  for k = 0 to ticks do
    String.iteri (fun i s ->
      let parity = if (8-i+k)/9 mod 2 = 0 then 1 else -1 in
      value := !value +. !weight *. float (parity * sign s)
    ) slots;
    weight := !weight *. float (ticks-k) /. (99. *. float (k+1))
  done;
  !value /. 72.

let () =
  let run divisions p ticks = donor ~divisions (Bumps p) ~hz:180 ~ticks in
  List.iter (fun (p,slots) ->
    List.iter (fun ticks ->
      let result = run 9 p ticks in
      balanced (Bumps p) result;
      near 1e-13 result.a (expected slots ticks)
    ) [0;1;200;300;450;1350]
  ) cases;
  List.iter (fun n -> assert (run n P 200 = run n Q 200)) [1;2;3];
  assert ((run 9 P 200).a < (run 9 Q 200).a);
  assert ((run 9 R 300).a > 0.);
  List.iter (fun hz ->
    let at divisions = (donor ~divisions (Bumps R) ~hz ~ticks:(5*hz/3)).a in
    assert (at 27 > 0. && at 81 < 0.)
  ) [180;360;720];
  let coarse launch = (donor ~divisions:1 launch ~hz:20 ~ticks:1).a in
  near 1e-15 (coarse Sine) 0.;
  near 1e-15 (coarse Visible) (0.98 *. 2. /. Float.pi)

(* Keep R, the grid and the clock fixed. Check each tick through the
   first return to positive values, including both exact zeros. *)
let () =
  for ticks = 0 to 356 do
    let exact = (reference (Bumps R) ~hz:180 ~ticks).a in
    let moved = (donor ~divisions:81 (Bumps R) ~hz:180 ~ticks).a in
    let check first last a =
      if first <= ticks && ticks <= last then assert (a < 0.) else assert (a > 0.) in
    if ticks = 250 || ticks = 350 then near 1e-15 exact 0. else check 251 349 exact;
    check 261 355 moved;
    if ticks = 255 then (near 5e-7 exact (-0.002768); near 5e-7 moved 0.000954)
  done

let reject f =
  match f () with
  | exception Invalid_argument _ -> ()
  | _ -> failwith "Expected invalid cuts or clock to be rejected"

let () =
  List.iter (fun cuts -> reject (fun () -> capture ~cuts P)) [[0];[18];[4;4];[9;4]];
  reject (fun () -> equal 4);
  reject (fun () -> translate (capture ~cuts:[] P) ~steps:(-1));
  reject (fun () -> donor ~divisions:81 Sine ~hz:20 ~ticks:1);
  reject (fun () -> advance Keep Upwind Sine ~hz:0 ~ticks:1)
