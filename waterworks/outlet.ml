(* Post-transport outlet. The free surface is the top of the stack.
   A corner charges its two faces against the same available water. *)
type withdrawal = Surface | Upper
type spill = { side : int; lane : int; volume_out : float; mg_out : float }

let discharge ~withdrawal ~send ~dx ~dt ~crest ~nx ~ny ~i ~j ~h ~u ~v ~dye =
  let sx = if i = 0 then -1 else if i = nx-1 then 1 else 0 in
  let sy = if j = 0 then -1 else if j = ny-1 then 1 else 0 in
  let faces = float (abs sx + abs sy) in
  if faces = 0. || h <= crest then h else
  let n = Array.length u and head = h -. crest in
  let jet = sqrt (2. *. 9.81 *. head /. 3.) in
  let each = min (min head (h /. 2.) /. faces)
    (dt /. dx *. (2. /. 3.) *. head *. jet) in
  if not (each > 0.) then invalid_arg "Unresolved discharge";
  let loss = each *. faces in
  let depth = h -. loss in
  let dz = h /. float n and target = depth /. float n in
  (* Either skim the top first or remove the same fraction of every
     upper donor. Keep the vertical order of all surviving material. *)
  let bottom = Array.make n 0. and left = Array.make n 0. in
  let mx = ref 0. and my = ref 0. and total = ref 0. and mg = ref 0. in
  for k = 0 to n-1 do
    let taken = match withdrawal with
      | Surface -> min dz (max 0. (loss -. float k *. dz))
      | Upper -> if k < n/2 then loss /. float (n/2) else 0.
    in
    mx := !mx +. taken *. u.(k);
    my := !my +. taken *. v.(k);
    mg := !mg +. taken /. dz *. dye.(k);
    left.(k) <- dz -. taken;
    total := !total +. left.(k);
    bottom.(k) <- !total
  done;
  let emit side lane = match send with
    | None -> ()
    | Some f -> f { side; lane; volume_out = each *. dx *. dx; mg_out = !mg /. faces }
  in
  if sy <> 0 then emit (if sy < 0 then 0 else 2) i;
  if sx <> 0 then emit (if sx < 0 then 3 else 1) j;
  (* The jet leaves with its own normal speed and the withdrawn
     tangent. Apply the difference from simple removal to the new
     upper half. This recovers Freeboard's refill for n = 2. *)
  let correction sign m =
    if sign = 0 then 0. else
      (m /. faces -. float sign *. each *. jet) /. (0.5 *. depth)
  in
  let du = correction sx !mx and dv = correction sy !my in
  let x = Array.copy u and y = Array.copy v and mark = Array.copy dye in
  let donor = ref 0 and a = ref 0. in
  for k = 0 to n-1 do
    let b = if k = n-1 then !total else float (k+1) *. target in
    let px = ref 0. and py = ref 0. and colour = ref 0. in
    while !a < b do
      let d = !donor in
      if left.(d) > 0. then begin
        let stop = min b bottom.(d) in
        let width = stop -. !a in
        if width <= 0. then invalid_arg "Unresolved spill remap";
        px := !px +. width *. x.(d);
        py := !py +. width *. y.(d);
        colour := !colour +. width /. dz *. mark.(d);
        a := stop
      end;
      if !a = bottom.(d) then incr donor
    done;
    u.(k) <- !px /. target +. (if k < n/2 then du else 0.);
    v.(k) <- !py /. target +. (if k < n/2 then dv else 0.);
    dye.(k) <- !colour
  done;
  depth
