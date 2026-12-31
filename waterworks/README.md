# Waterworks

## Play Impulse

[Open the film](https://protonk.github.io/a-pulso/waterworks/). It
starts at tick 84, on the first hand push of the second stroke.
**Will removing it spill more water by 1.50 s?** Try a prediction.

1. Press **Remove push**. The hoop has already acted. Both films
   stop before it acts again. Choose **Repeat the old pushes**,
   **Let them respond** or **Take both out**.
2. Press **Play** or step one tick at a time. Switch between **Kept**
   and **Removed** without moving the playhead. Watch the sign of
   Removed minus Kept. Change the continuation and try the same
   prediction again.
3. **Restore** the original, then try **Whole second stroke**. Choose
   how the hoop acts during the gap at tick 85 and whether to release
   both at tick 114. Scrub the strip to try another single push.
   The responding option needs a [verified preparation](record_test.js).
   This film has one for the tick 84 hand edit and the whole stroke.
4. In **Four corners**, try the same hand push with two histories and
   two futures. Each cell uncovers its own difference at the deadline.
   Cover them again to try a new prediction.

To mark both runs, pause, open **Contrast dye** and tap the pool or
focus it and aim with the arrow keys. Choose the layer, radius in cm
and mass in mg. A drop acts once before the selected tick. A pour
delivers the entered mass over 12 ticks, starting here. The part of the
disk outside the pool stays in the bottle. Try dosing before the cut,
then after it. Doses stay on the strip through edits and restores.
**Undo dose** removes the last addition. **Clear dye** removes all.

For a first comparison, drop 1 mg into the upper layer at tick 84
using **Corner** and the default 6 cm radius. Remove the hand push,
repeat the old pushes and run to 1.50 s. The two columns show
0.429 µg and 0.718 µg over the rim. The disk is centred at
(9.85, 4.85) m. **Wall cell** aims at the cell from the earlier
[tick 72 release](#follow-a-drop). These amounts describe the
ordinary grid and clock.
The [same drop on finer grids](DEFORMATION.md#does-the-spill-comparison-survive)
recovers much less, even as more water goes over.

The [player](../site/waterworks/) makes the recording locally with
Freeboard's ordinary JavaScript solver. Each visit starts fresh. For a
local run, serve the site from the repository root with

```sh
python3 -m http.server 8000 --bind 127.0.0.1 --directory site
```

Then visit `http://127.0.0.1:8000/waterworks/`. The film needs a
browser with module workers. The experiments below run independently
of the player.

## Stretch a drop

Try [a fold beside a filament](DEFORMATION.md). From the repository
root, run the hand and hoop, test the bottle on prescribed folds,
then rotate a flow that should leave all the dye upstairs.

```sh
deno run waterworks/compare.js hoop
deno run waterworks/deformation.js
deno run waterworks/compare.js rotation
deno test waterworks
```

`compare.js` writes one JSON object per trial. In `hoop`, compare
`surfaceLine.crossings` with and without the hoop. Read the small
disk's short-axis RMS width in metres at `disk.upper.patch.minor`,
then `disk.upper.patch.raster.minor` and `disk.bottle.upper.minor`.
The first two use the same point samples. The third weighs cell
centres by the dye left in the upper half. In `rotation`, read
`lower` in mg from a 1 mg dose. Only the prescribed control has a
known zero target.

Use Node 24 for `node waterworks/refine.js 3 hoop` or replace `hoop`
with `rotation`, `fold`, `corner`, `overlap`, `paths` or `cut`.
Scales 1, 3 and 5 keep lengths in metres. Without an experiment
name the original tick 72 release still runs. The experimental
solvers and limited slope tracer stay outside the player and worker.

## Which way does the disk start?

Try the [four-cell riddle](RIDDLE.md) and [work through the two
releases](TURN.md). Both preparations have the same cell momenta
and first moments. A small disk wholly inside one cell distinguishes
them. Run the [OCaml experiment](mirror.ml) and the separate
Freeboard wall checks from the repository root.

```sh
(cd waterworks && dune exec ./mirror.exe)
deno run waterworks/compare.js wall
deno run waterworks/compare.js adjustment
```

For either wall check, use `node waterworks/refine.js 3 wall` or
`node waterworks/refine.js 3 adjustment` with scales 1, 3 or 5.
The [Lean proofs and formula checks](../examples/Water/README.md#how-much-did-the-four-faces-turn-the-water)
tie the standalone OCaml calculation and JavaScript experiments together.

## Which differences survive a wait?

Start with two tests whose answers we can calculate independently.
Run them from the repository root with just OCaml and Dune.

```sh
cd waterworks
dune exec ./stripes.exe
dune exec ./depth.exe
```

In [Stripes](STRIPES.md) compare three preparations at 2.50 and
7.50 seconds. All three read zero. Try an earlier date, then follow
the sign of R as the donor grid resolves more of each stripe.
In [Depth](DEPTH.md) start with zero current in every quarter of
a column. Wait 0.25 seconds and ask which way the hoop would feel
the water moving. Compare keeping eight slabs with refitting from
the two half averages just once.

## Compare two pools

Give the [sealed basin](BASIN.md) the same hidden current in a
10 × 5 m pool. Count the litres going each way across a line and
weigh the dye on the far side. Next try a current every grid sees.
Let the water move for a quarter second. Compare one free contact
and one powered contact with Freeboard's. The second command also
uses Deno.

```sh
cd waterworks
dune exec ./layers.exe
dune exec ./basin_reference_test.exe -- --layers
```

Ask [which slab crossed](ORDERING.md) when two preparations have
the same work and initial contact. Use [two labels](LABELS.md)
to separate a misplaced boundary from forgotten order.
Then [open the rim](CONTEST.md) and drive the pools from rest
with the same hand and hoop commands. Run the JavaScript and OCaml
trials at four water intervals per contact, then try eight.

```sh
deno run waterworks/contest.js --subdivisions 4 --near-dose
cd waterworks
dune exec ./contest.exe -- --layers 8 --subdivisions 4 --near-dose
```

The [performance experiments](performance/) keep the full fold,
the passive response of every release address and all histories
of a two-cell stretch. They also compare two ways to damp a column
through the first live spill. Compare the CPU measurements or export
the same inputs and expected outputs for another backend.

## Listen to a release

**How high can we set the rim and still hear a spill?** Take the water
from [Freeboard](https://protonk.github.io/a-pulso/freeboard/) in the
middle of a gesture. Lift the hand and remove the hoop. A bell can hear
the water at the wall. Give the experiment only yes or no answers and
see how closely it can find the dividing height.

The second experiment asks [which water went over](#follow-a-drop).
OCaml asks the questions. A local Deno process runs the
[ordinary Freeboard solver](../site/freeboard/fluid.js). No browser,
third-party OCaml library or second checkout is needed.

## Run the experiment

Use a 64-bit OCaml 5 toolchain, Dune 3 and Deno 2 on a little-endian
Unix host. We tested OCaml 5.5.2, Dune 3.25.0 and Deno 2.9.10.
From the repository root run

```sh
cd waterworks
dune exec ./excursion.exe
```

This prepares the [moving hand and hoop](../examples/freeboard/outlet.mjs)
to tick 72 at 120 Hz, saves the water to a temporary file, reads it back
and runs 15 trials. The command checks the measured results as it goes.
To separate preparation from replay, give a fresh filename on the first
invocation. Both commands below run inside `waterworks/`.

```sh
dune exec ./excursion.exe -- --save /tmp/tick-72.water
dune exec ./excursion.exe -- --replay /tmp/tick-72.water
```

The demonstration checks a particular preparation. Use the library
below to try other dates, heights and questions.

## What can the bells tell us?

* **Find the dividing height.** Listen to a sealed pool from 0.60 to
  1.50 s. Try 1.460 and 1.650 m, then eight midpoints. At 120 Hz the
  search puts the peak in (1.63515625, 1.6358984375] m. Read the full
  measurements afterwards to check it. At the exact peak the water
  touches the setting and the bell stays silent.
* **Open the rim.** The sealed crossing predicts the first spill only
  while the histories agree. At 1.460 m the right wall first sends
  0.807149 mL through lanes 64–66 at 0.650 s. The open trials check
  the first step, date and all tied faces. Use their actual discharges
  to measure the volume through 1.50 s.
* **Ask when it happened.** On the four clocks, 120 through 960 Hz,
  [two heights](../FREEBOARD-PLAN.md#what-did-the-instrument-settle)
  suffice to classify the 1.620 m crossing as early, late or absent.
  Delay the same water two ticks while preserving sweep order. The
  peak and both answers survive but the first crossing moves from
  0.841667 to 0.858333 s. A bell that stops at 0.85 s resolves this
  conflict. The checked table covers the listed trials.
* **Change the order.** At tick 73 start the same water twice. At
  1.636 m the answer changes with the direction of the first sweep.
  In ordinary play tick parity picks that direction. Here a change
  of launch date and a change of sweep order are separate choices.

Read the [notebook](../FREEBOARD-PLAN.md#try-tick-72) for the preparation,
clock sensitivity and further questions. These thresholds describe the
sampled model on a 192 × 96 grid.

## Ask a different question

Use the wrapped Dune library `waterworks` in this project. Start with
[Trial](trial.mli) and [Instrument](instrument.mli).
This function asks if the three right-wall lanes can hear the wave
by 0.65 s, then measures the loss over the whole rim through 1.50 s.

```ocaml
open Waterworks

let listen () =
  let open Trial in
  match prepare 72 with
  | Stopped { reached_tick; _ } -> Error reached_tick
  | Ready water ->
      match batch water [release ~until:180 Sealed; release ~until:180 (Rim 1.46)] with
      | [closed; opened] ->
          let bell = Instrument.bell ~until:0.65 ~faces:[256; 257; 258] in
          Ok (bell closed.trace 1.46, spill opened)
      | _ -> failwith "Expected two trials"
```

* **Preparation.** A stopped preparation supplies no release at the
  requested date. Once ready, the water starts each branch independently.
  `Trial.release` takes an absolute end tick on the chosen clock.
  `~launch:{ tick = 144; hz = 240; first = Y }` keeps the 0.60 s start
  and first sweep, with a shorter water step. Use `~until:360` on that
  clock to keep the 1.50 s deadline.
* **Interruption.** Both stages accept `~budget` in whole ticks.
  For the example use `~budget:5` on both releases to stop just before
  the first spill. A silent prefix then gives `Unknown`. At six ticks
  the bell says `Yes`. Neither run gives a volume through 1.50 s.
  Save the last reached water with `Trial.save`, reload it with
  `Trial.load` and run to the original deadline to finish.
* **Measurements.** Dates are absolute seconds. Each accepted pair
  of sweeps records its length and the wall depths in metres before
  discharge. Faces run far, right, near, left, starting at 0, 192,
  288 and 480. Both faces of a corner are present. `Trial.spill`
  sums the sends during the requested interval in cubic metres.
  `Trial.escaped` includes earlier losses.

## Follow a drop

From the repository root run

```sh
dune exec --root waterworks ./contrast.exe
```

The [experiment](contrast.ml) makes three predictions and checks them
against the water and dye actually collected.

* **Can the water move both ways at once?** Hang a curtain at $y=2.5$ m
  across columns 84–107. One litre crosses each way on the same sweep.
  Both half-litre bells ring. Net flow is zero. A 1 mg drop straddling
  the curtain sends 13.714286 µg across in the direction of its layer.
* **Did the first spill come from where the hand stopped?** From tick
  72 to 78, trace the three opening sends back to the release. A 1 mg
  drop at the hand contributes zero. The same dose beside the wall
  contributes 0.234655 µg. Repeat both forwards. The [refinement
  trials](../FREEBOARD-PLAN.md#does-the-same-drop-reach-the-cup) show how
  strongly the amounts depend on the grid and clock.
* **Can a drop release clear water?** A sensor at lane 85 opens the
  rim. Lane 90 sends 30.760048 mL, containing zero trigger dye.
  Withhold the dose and compare the live gate with the recording.
  On the recorded openings mark the water at lane 90 instead.

Here is the wall dose with a [bottle](bottle.mli) and a collection
window. The report holds the plan and readings for the reached prefix.
The selected fractions concern the water at launch.

```ocaml
open Waterworks

let wall_drop water =
  let dx = 10. /. 192. in
  let open Bottle in
  let disk = { x = 191.5 *. dx; y = 65.5 *. dx; radius = 0.01; layer = Upper } in
  let doses = [Drop { disk; tick = 72; mg = 1. }] in
  let trace = { faces = [256; 257; 258]; after = 0.60; until = 0.65 } in
  let bottle = plan ~doses ~trace () in
  let job = Trial.release ~bottle ~until:78 (Trial.Rim 1.46) in
  match Trial.batch water [job] with
  | [{ dye = Some result; _ }] -> result
  | _ -> failwith "Missing bottle report"
```

* A disk is uniform in area. Each receiving cell mixes its share
  through the selected half-column. The part outside stays in the
  bottle. A `Pour` gives mg/s over absolute seconds. Each tick takes
  its overlap once at the start, even when the solver subdivides it.
* The [tracer](../site/waterworks/dye.js) uses the solver's **accepted** transfers in
  each layer. It includes the exchange that restores equal depths,
  both exits of a corner and a single refill. It has no explicit
  diffusion. The report measures the loss of $\sum V c^2$ in mg²/L
  during horizontal mixing, layer exchange and refill. We stop at the rim.
* `Trial.masses` returns the final mg in row order, upper grid then
  lower. `readings.(i).recovered` gives mg in the order of
  `trace.steps.(i).sends`. A curtain's line is the first column or row
  on the positive side of the chosen axis. Lanes run from `start`
  inclusive to `stop` exclusive. `Trial.curtain_bell` sums one layer
  and direction in litres over the listening window.
* A live gate reads the upper mg/L just before discharge. A reading
  strictly above its threshold selects the open height for the **next
  accepted test**. Otherwise the release boundary applies. Use
  `~settings:(Bottle.settings result)` to repeat its actual settings,
  holding each from its date until the next change. Water arriving at
  the rim determines the new discharge.
* `~trace` requests [source fractions](source.js) for the given
  faces and dates in (after, until]. An incomplete window yields
  `None`. We replay water forwards in blocks of up to eight ticks
  and apply the transfers backwards to weights. The entry at
  `65 * 192 + 191` predicts the share of a launch dose in that
  upper cell. For a later dose start from the cut at its date.
  New gate decisions or pushes call for a fresh calculation.

## Check a release

From the repository root run

```sh
deno fmt --check
deno lint
deno test --cached-only waterworks
dune runtest --root waterworks
```

The [adapter tests](pool_test.js) compare the fields, dates, steps and
sends to direct Freeboard runs. The [instrument tests](instrument_test.ml)
exercise windows, tied crossings, interrupted records and the finite
table checker. The [replay tests](trial_test.ml) stop after a spill,
restore the correct next sweep and require byte-identical final water.
They also try a rim at the exact sealed peak and at the next lower
representable height.

The [bottle tests](bottle_test.ml) save a pending gate decision and
resume a pour. The [two-stroke experiment](gestures_test.js) removes
a gesture while keeping either the second path or its recorded pushes.
The [Impulse checks](impulse_test.js) compare all eight runs, every
tick and the transported tips against uninterrupted playback. To run
just the film tests with Node 24, use
`node --test waterworks/record_test.js waterworks/impulse_test.js`.
Run the optional [grid comparison](refine.js) under Node 24 from the root
with `for scale in 1 3 5; do node waterworks/refine.js "$scale"; done`.

To bring your own ordinary pool from a Deno program, call
[`capture(pool)`](pool.js) **between ticks**. For a file that OCaml
can load, write the result of `await releaseBytes(pool)` from
[worker.js](worker.js). The latter needs read access to the worker
directory and the Freeboard sources. The original pool can keep playing.
This copy supports detached water only. The new boundary is an explicit
input to each trial.

A water snapshot takes 737,376 bytes. Its 96-byte header gives the format,
a digest of the solver and adapter sources, the grid, tick, rate,
next sweep and cumulative volume out. Five little-endian binary64
fields follow in row order. The worker checks the revision before
replay. The hoop now records individual additions and the tracer lives
in the site. Prepare fresh water for releases saved before Impulse,
including revisions `955869b` and `867d659`. A program
running elsewhere can set `WATERWORKS_WORKER` to the absolute path
of `worker.js` in its checkout.

A marked snapshot takes 1,032,328 bytes. It also holds two grids
of dye masses and the live gate's rule and pending setting. Resume
with a bottle plan, supplying the original absolute dose schedule
and any recording again. Keep the same rule and boundary to resume
a live gate, or supply dated settings to replace it explicitly.
Use `Bottle.plan ()` for a passive continuation with no further
doses. Each report starts with the saved mass still in the pool.
Keep the earlier report for dye already recovered. `Trial.same_water`
compares the revision, grid, clock, water fields and volume out
independently of the dye and gate.

Each batch uses one local Deno process. The OCaml caller keeps all
results in memory. Wall heights alone cost 4,608 bytes per accepted
step, with 110 such steps in the original 120 Hz release. Use smaller
batches for longer searches. A budgeted stop is reproducible. A failed
worker or malformed record raises an error and supplies no verdict.
