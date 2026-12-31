(* One accepted step on nine unit squares. Compare two arrangements
   of the same velocities within each quarter of the water. *)
open Waterworks
open Printf
module B = Basin

let near x y =
  if not (abs_float (x -. y) < 2e-14) then
    failwith (sprintf "Expected %.17g, measured %.17g" x y)

let eight n swap =
  let speeds = [|5;7;7;5;1;3;3;1|] in
  Array.init n (fun k ->
    let i = 8*k/n in
    float speeds.(if swap then i lxor 1 else i) /. 4.)

(* Keep donor 63, the last upper slab, identical. Exchange only 61
   and 62 and their partners at the top of the upper half. *)
let deep swap =
  Array.init 128 (fun k ->
    let i = k mod 64 in
    let d = min i (63-i) in
    let d = if swap && k < 64 && (d = 1 || d = 2) then 3-d else d in
    (if k < 64 then 1.25 else 0.25) +. (if d mod 4 < 2 then 0. else 0.5))

let check_start v =
  let n = Array.length v in
  for quarter = 0 to 3 do
    let total = ref 0. and square = ref 0. in
    for i = quarter*n/4 to (quarter+1)*n/4 - 1 do
      total := !total +. v.(i);
      square := !square +. v.(i) *. v.(i)
    done;
    let width = float (n/4) in
    assert (!total = width *. (if quarter < 2 then 1.5 else 0.5));
    assert (!square = width *. (if quarter < 2 then 37. /. 16. else 5. /. 16.))
  done;
  (* First moment about the centre of each half. *)
  List.iter (fun start ->
    let moment = ref 0. in
    for i = 0 to n/2 - 1 do
      moment := !moment +. float (2*i+1-n/2) *. v.(start+i)
    done;
    assert (!moment = 0.)
  ) [0; n/2]

type reading = {
  upper : float; lower : float; contact : float;
  quarters : float array;
  crossing : B.slice list
}

let run r v =
  check_start v;
  let n = Array.length v in
  let basin = B.make ~nx:3 ~ny:3 ~layers:n ~dx:1. (fun i _ ->
    let u = if i = 2 then Array.map (~-.) v else v in
    {h = 1.; u; v; dye = Array.make n 0.}) in
  assert ((B.inventory basin).kinetic = 189. /. 16.);
  let quarters = Array.make (9*2*4*2) 0. and count = ref 0 in
  let observe (f : B.transfer) =
    incr count;
    let speed = v.(f.slab) in
    let q = if f.x_face && f.i = 1 then 0. else r *. speed /. float n in
    near q f.volume;
    near (q *. (if f.i = 2 then -.speed else speed)) f.tangent;
    let face = 2*(3*f.j+f.i) + Bool.to_int f.x_face in
    let k = 2*(4*face + 4*f.slab/n) in
    quarters.(k) <- quarters.(k) +. f.volume;
    quarters.(k+1) <- quarters.(k+1) +. f.tangent
  in
  let donors = Array.make n 0. and recipients = Array.make n 0. in
  let crossed = ref [] in
  let overlap (s : B.slice) =
    if s.col = 1 && s.row = 1 then begin
      assert (s.thickness > 0.);
      assert (s.donor < n/2 || s.recipient >= n/2);
      near v.(s.donor) s.velocity_y;
      donors.(s.donor) <- donors.(s.donor) +. s.thickness;
      recipients.(s.recipient) <- recipients.(s.recipient) +. s.thickness;
      if s.donor < n/2 && s.recipient >= n/2 then crossed := s :: !crossed
    end
  in
  let step = B.step ~limit:r ~mixing:(fun _ _ -> 0.) ~observe ~overlap basin in
  assert (!count = 12*n);
  assert (step.dt = r && step.mix_energy = 0.);
  let c = B.cell basin 1 1 and column = B.column basin in
  near (1. +. r) c.h;
  Array.iteri (fun i a -> near ((1. +. r *. v.(i)) /. float n) a) donors;
  Array.iter (near (c.h /. float n)) recipients;
  let m,s = Column.moments column c.v in
  { upper = m +. s; lower = m -. s; contact = Column.read column Halves c.v;
    quarters; crossing = List.rev !crossed }

let width crossing =
  List.fold_left (fun h (s : B.slice) -> h +. s.thickness) 0. crossing

let trace reading =
  List.map (fun (s : B.slice) -> s.donor,s.recipient) reading.crossing

let describe steps =
  String.concat " " (List.map (fun (from, dest) -> sprintf "%d→%d" from dest) steps)

(* Each upper half gives r/4 metres to the lower half. Check the
   resulting momentum from the velocities on the actual overlaps. *)
let pair profile r expected_gap =
  let a = run r (profile false) and b = run r (profile true) in
  Array.iter2 near a.quarters b.quarters;
  List.iter (fun reading ->
    near (r /. 4.) (width reading.crossing);
    let sent = List.fold_left (fun m (s : B.slice) ->
      m +. s.thickness *. s.velocity_y) 0. reading.crossing in
    near ((1.5 +. 37. *. r /. 16. -. 2. *. sent) /. (1. +. r)) reading.upper;
    near ((0.5 +. 5. *. r /. 16. +. 2. *. sent) /. (1. +. r)) reading.lower
  ) [a;b];
  near expected_gap (a.upper -. b.upper);
  near expected_gap (b.lower -. a.lower);
  near ((sqrt 2. -. 1.) *. expected_gap) (a.contact -. b.contact);
  a,b

let first_donor n =
  let a,b = pair (eight n) (1. /. 16.) (1. /. 68.) in
  assert (a.quarters = b.quarters);
  near (411. /. 272.) a.upper; near (143. /. 272.) a.lower;
  near (407. /. 272.) b.upper; near (147. /. 272.) b.lower;
  assert (trace a = [n/2-1,n/2] && trace b = trace a);
  printf "%4d  %.9f   %.9f   %+.9f   %s\n"
    n a.upper b.upper (a.contact -. b.contact) (describe (trace a))

(* In metres, the demand r/4 exceeds donor 63's supply (1+5r/4)/128
   by (123r-4)/512. Every binary64 r here is k/2^57. Keep the residual
   as an integer so the sign survives even when 123. *. r rounds to 4. *)
let residual r =
  assert (1. /. 32. <= r && r <= 1. /. 16.);
  let k = Int64.of_float (Float.ldexp r 57) in
  Int64.sub (Int64.mul 123L k) (Int64.shift_left 1L 59)

let demand r = Float.ldexp (max 0. (Int64.to_float (residual r))) (-66)

let from62 reading =
  width (List.filter (fun (s : B.slice) -> s.donor = 62) reading.crossing)

let second_donor r =
  let expected = demand r /. (1. +. r) in
  let a,b = pair deep r expected in
  List.iter (fun reading ->
    near (demand r) (from62 reading);
    (* Check the identities away from the disputed cut. Leave every
       positive sliver visible at it, even one below the error bound. *)
    let last = if r /. 4. > (1. +. r) /. 128. then [63,64; 63,65] else [63,64] in
    let observed = trace reading in
    let both = (62,64) :: last in
    if demand r > 2e-14 then assert (observed = both)
    else if (1. +. 1.25 *. r) /. 128. -. r /. 4. > 2e-14 then assert (observed = last)
    else assert (observed = both || observed = last)
  ) [a;b];
  expected,a,b

let rounded = 4. /. 123.
let offset i =
  Int64.float_of_bits (Int64.add (Int64.bits_of_float rounded) (Int64.of_int i))

let print_pair label r =
  let expected,a,b = second_donor r in
  let ids = describe (trace a) in
  let both = if trace a = trace b then ids else ids ^ " / " ^ describe (trace b) in
  printf "%8s   %.18f   %+.5e   %+.5e   %s\n" label r expected (a.upper -. b.upper) both

let scan () =
  printf "\nDonor changes at offsets from rounded 4/123, in binary64 steps\n";
  printf "offset   predicted width from 62 (m)    measured A     measured B\n";
  let previous = ref None in
  for i = -1024 to 1024 do
    let r = offset i in
    let _,a,b = second_donor r in
    let current = Some (trace a,trace b) in
    if current <> !previous then
      printf "%+6d   %27.5e   %12.5e   %12.5e\n" i (demand r) (from62 a) (from62 b);
    previous := current
  done

let () =
  printf "One step at r = 1/16. Centre speeds in m/s. Slabs numbered from 0.\n";
  printf "   n    upper A       upper B      contact A−B    donor→recipient\n";
  List.iter first_donor [8;16;32;64];
  assert (residual (Float.pred rounded) = -62L);
  assert (residual rounded = 61L);
  assert (residual (Float.succ rounded) = 184L);
  near (59. /. 8704.) (demand (1. /. 16.) /. (1. +. 1. /. 16.));
  printf "\n128 slabs. At exactly 4/123 the second donor sends zero.\n";
  printf "Offsets count binary64 steps from 4/123 rounded upward.\n";
  printf "                       r       predicted     measured     actual crossings\n";
  printf "                               upper A−B     upper A−B    A and B (or A / B)\n";
  print_pair "1/32" (1. /. 32.);
  List.iter (fun i -> print_pair (sprintf "%+d" i) (offset i)) [-1024;-300;-1;0;1;1024];
  List.iter (fun d -> print_pair (sprintf "1/%d" d) (1. /. float d)) [30;24;16];
  match Array.to_list Sys.argv with
  | [_] -> ()
  | [_;"--scan"] -> scan ()
  | _ -> invalid_arg "Usage: ordering.exe [--scan]"
