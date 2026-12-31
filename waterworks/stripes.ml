open Waterworks
open Stripe
open Printf

let trials = ["P", P; "Q", Q; "R", R]
let full pattern steps =
  (Option.get (translate (capture ~cuts:(equal 18) pattern) ~steps)).a72

(* The finite observer receives only the requested record. *)
let ask question observe target =
  let column f = List.map (fun (name,p) -> name, f p) trials in
  let histories = List.map fst trials in
  let readings = column observe and answers = column target in
  let evidence = Instrument.recover ~histories ~readings ~answers in
  assert (Instrument.check ~histories ~readings ~answers evidence);
  printf "  %s  " question;
  match evidence with
  | Conflict (x,y) -> printf "%s and %s look identical but disagree.\n" x y
  | Table _ -> printf "Yes on P, Q and R.\n"

let counts () =
  print_endline "Exact 72 A from eighteen half-strips, with time in seconds";
  print_endline "         0    10/9     5/3    2.50    7.50";
  List.iter (fun (name,p) ->
    printf "  %s" name;
    List.iter (fun steps -> printf "%7d" (full p steps)) [0;4;6;9;27];
    print_newline ()
  ) trials;
  let thirds p = totals (capture ~cuts:(equal 3) p) in
  let scheduled p = totals (capture ~cuts:[4;9] p) in
  let early p = full p 4 and later p = full p 6 < 0 in
  ask "Do A at 2.50 and 7.50 s determine A at 10/9 s?"
    (fun p -> full p 9, full p 27) early;
  ask "Do equal thirds determine A at 10/9 s?" thirds early;
  ask "Do the scheduled cuts determine A at 10/9 s?" scheduled early;
  ask "Do the scheduled cuts determine the sign at 5/3 s?" scheduled later;
  ask "Do equal thirds determine that sign?" thirds later

let sine () =
  print_endline "\nSine launch, A on the original eight rows at 20 Hz";
  print_endline "                             2.50 s       7.50 s";
  let show label at = printf "  %-22s %+.8f  %+.8f\n" label (at 50) (at 150) in
  show "Translation" (fun ticks -> (reference Sine ~hz:20 ~ticks).a);
  let measured name rule flux =
    show name (fun ticks ->
      let a = (advance rule flux Sine ~hz:20 ~ticks).a in
      assert (abs_float (a -. mode rule flux Sine ~hz:20 ~ticks) < 2e-8);
      a)
  in
  measured "Keep, d=1, RK4" Keep Upwind;
  measured "Rebuild, d=1, RK4" Rebuild Upwind;
  measured "Keep, d=5, RK4" Keep Diffusive;
  measured "Rebuild, d=5, RK4" Rebuild Diffusive;
  measured "Half rows, d=1, RK4" Half_rows Upwind

let transfers () =
  print_endline "\nOrdinary donor at 180 Hz, A on the original eight rows";
  print_endline "  Cells per row       P 10/9 s     Q 10/9 s      P 5/3 s      R 5/3 s";
  let show label run =
    let value p ticks = (run (Bumps p) ~hz:180 ~ticks).a in
    printf "  %-14s  %+.8f  %+.8f  %+.8f  %+.8f\n" label
      (value P 200) (value Q 200) (value P 300) (value R 300)
  in
  show "Translation" reference;
  List.iter (fun divisions -> show (string_of_int divisions) (donor ~divisions))
    [1;3;9;27;81];
  print_endline "\nTick 33 at 20 Hz, 1.65 s. Use the specified bump inside a strip.";
  List.iter (fun p ->
    let at run = (run (Bumps p) ~hz:20 ~ticks:33).a in
    printf "  %s   translation %+.8f   nine-cell donor %+.8f\n"
      (if p = P then "P" else "R") (at reference) (at (donor ~divisions:9))
  ) [P;R]

let () = counts (); sine (); transfers ()
