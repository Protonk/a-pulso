(* Isolate one pass over two velocity components in 192 x 96 columns.
   Use identical synthetic inputs, including one scuffed tile. Preparing
   local clocks, resetting inputs and comparing bits are outside timing. *)
open Waterworks
open Printf

let columns = 192*96
let samples = 7

let compare n =
  let column = Column.make n in
  let clocks = Array.init columns (fun k ->
    let h = 1.12 +. float (k mod 127 - 63) /. 1024. in
    let rate = 0.09 *. 1.12 *. 1.12 in
    let rate = if k = 192+17 then 1.1 *. rate else rate in
    Torque.Double.clock rate (1. /. 480.) h) in
  let u = Array.init columns (fun k ->
    Array.init n (fun j -> float ((k + 7*j) mod 31 - 15) /. 16.)) in
  let v = Array.init columns (fun k ->
    Array.init n (fun j -> float ((3*k + j) mod 29 - 14) /. 32.)) in
  let runner damp =
    let x = Array.make_matrix columns n 0. and y = Array.make_matrix columns n 0. in
    let run () =
      for k = 0 to columns-1 do
        Array.blit u.(k) 0 x.(k) 0 n;
        Array.blit v.(k) 0 y.(k) 0 n
      done;
      let start = Sys.time () in
      for k = 0 to columns-1 do
        damp column ~time:clocks.(k) x.(k) y.(k)
      done;
      Sys.time () -. start
    in
    run,x,y
  in
  let separate,a,b = runner (fun c ~time u v ->
    Column.damp c ~time u;
    Column.damp c ~time v) in
  let paired,x,y = runner Column.damp_pair in
  let old = Array.make samples 0. and both = Array.make samples 0. in
  let check u v =
    Array.iter2 (Array.iter2 (fun a b ->
      assert (Int64.bits_of_float a = Int64.bits_of_float b))) u v
  in
  (* Warm up both kernels, then alternate which goes first. *)
  for i = -1 to samples-1 do
    let measure run log =
      let elapsed = run () in
      if i >= 0 then log.(i) <- elapsed
    in
    if i mod 2 = 0 then (measure separate old; measure paired both)
    else (measure paired both; measure separate old);
    check a x;
    check b y
  done;
  let show name times =
    let sorted = Array.copy times in
    Array.sort Float.compare sorted;
    printf "%3d  %-8s  %9.2f   " n name (1e9 *. sorted.(samples/2) /. float columns);
    Array.iter (printf " %.6f") times;
    print_newline ()
  in
  show "separate" old;
  show "paired" both

let () =
  printf "One pass of %d synthetic columns. Both velocities checked bit for bit.\n" columns;
  printf "  n  damping   ns/column    seven CPU samples in seconds per pass\n";
  List.iter compare [2;4;8;16;32]
