(* Isolate one pass over two velocity components in 192 x 96 columns.
   Use identical synthetic inputs, including one scuffed tile. Preparing
   local clocks, resetting inputs and comparing bits are outside timing. *)
open Waterworks
open Printf

let columns = 192*96
let samples = 7

let prepare n =
  let clocks = Array.init columns (fun k ->
    let h = 1.12 +. float (k mod 127 - 63) /. 1024. in
    let rate = 0.09 *. 1.12 *. 1.12 in
    let rate = if k = 192+17 then 1.1 *. rate else rate in
    Torque.Double.clock rate (1. /. 480.) h) in
  let u = Array.init columns (fun k ->
    Array.init n (fun j -> float ((k + 7*j) mod 31 - 15) /. 16.)) in
  let v = Array.init columns (fun k ->
    Array.init n (fun j -> float ((3*k + j) mod 29 - 14) /. 32.)) in
  clocks,u,v

let compare n =
  let column = Column.make n in
  let clocks,u,v = prepare n in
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

let bits = Int64.bits_of_float
let factor time k =
  let w = float (2*k+1) in
  exp (-.w *. w *. time)

(* Compare the clocks themselves, their rounded factors and the final
   profile separately. Report what this math library returned. *)
let challenge column =
  let n = Column.count column and h = 1.12 in
  let rate = 0.09 *. h *. h in
  let run r depth =
    let time = Torque.Double.clock r (1. /. 480.) depth in
    let u = Column.prepare column [1,1.; 15,1.] in
    Column.damp column ~time u;
    time,Array.init n (factor time),u
  in
  let changed a b =
    let count = ref 0 in
    Array.iter2 (fun x y -> if bits x <> bits y then incr count) a b;
    !count
  in
  let _,base,reference = run rate h in
  printf "Modes 1 and 15 at 480 Hz. Differences against the first row, binary64 bits.\n";
  List.iter (fun (name,r,depth) ->
    let time,factors,u = run r depth in
    printf "%s, clock %016Lx, changed factors %d/%d, changed outputs %d/%d\n"
      name (bits time) (changed base factors) n (changed reference u) n;
    Array.iter (fun x -> printf " %016Lx" (bits x)) u;
    print_newline ()
  ) ["h = 1.12, r",rate,h; "next depth, r",rate,Float.succ h;
     "2h, 4r",4. *. rate,2. *. h; "h, 1.1r",1.1 *. rate,h]

let export dir =
  let n = 8 in
  let clocks,u,v = prepare n and column = Column.make n in
  (* Column.t is opaque. Rebuild the midpoint samples in Column.make's
     operation order and verify them by replaying both full fields. *)
  let dz = Float.pi /. (2. *. float n) in
  let basis = Array.init n (fun k -> Array.init n (fun j ->
    cos (float (2*k+1) *. (float j +. 0.5) *. dz))) in
  let dot a b =
    let sum = ref 0. in
    for j = 0 to n-1 do sum := !sum +. a.(j) *. b.(j) done;
    !sum
  in
  let verify time input output =
    let modes = Array.mapi (fun k row ->
      2. /. float n *. dot row input *. factor time k) basis in
    let separate = Array.copy input in
    Column.damp column ~time separate;
    Array.iteri (fun j value ->
      if bits value <> bits separate.(j) || bits value <> bits (dot basis.(j) modes)
      then failwith "Damping fixture differs from separate damping or basis replay"
    ) output
  in
  let x = Array.map Array.copy u and y = Array.map Array.copy v in
  Array.iteri (fun k time ->
    Column.damp_pair column ~time x.(k) y.(k);
    verify time u.(k) x.(k);
    verify time v.(k) y.(k)
  ) clocks;
  let factors = Array.map (fun t -> Array.init n (factor t)) clocks in
  let files = ["clock",[|clocks|]; "basis",basis; "factor",factors;
               "u-in",u; "v-in",v; "u-out",x; "v-out",y] in
  let path name = Filename.concat dir ("damping-8." ^ name ^ ".f64") in
  List.iter (fun (name,_) ->
    if Sys.file_exists (path name) then failwith ("Already exists: " ^ path name)
  ) files;
  List.iter (fun (name,rows) ->
    let width = Array.length rows.(0) in
    let bytes = Bytes.create (8*width) in
    Out_channel.with_open_gen [Open_wronly; Open_creat; Open_excl; Open_binary] 0o644 (path name)
      (fun oc -> Array.iter (fun row ->
        Array.iteri (fun j x -> Bytes.set_int64_le bytes (8*j) (bits x)) row;
        output_bytes oc bytes
      ) rows)
  ) files;
  challenge column

let () =
  match Array.to_list Sys.argv with
  | [_] ->
      printf "One pass of %d synthetic columns. Both velocities checked bit for bit.\n" columns;
      printf "  n  damping   ns/column    seven CPU samples in seconds per pass\n";
      List.iter compare [2;4;8;16;32]
  | [_; "--export"; dir] -> export dir
  | _ -> invalid_arg "Usage: damping.exe [--export DIR]"
