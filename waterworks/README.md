# Waterworks

What changes when we remove a push, raise the rim or give the water
more layers? Run these experiments without a browser. Start with a
recording below, [listen for a spill](#listen-to-a-release) or
[compare two pools](#compare-two-pools). Use the repository root
for each command block unless it says otherwise.

## Remove a push

**Can removing one push save water now and spill more later?**
Run the Impulse tests with Node 24.

~~~sh
node --test waterworks/record_test.js waterworks/impulse_test.js
~~~

In [history B](impulse_test.js) the hoop has already acted when
we omit the first hand push of the second stroke at tick 84.
Keep the later [recorded additions](../site/waterworks/record.js)
in contact order. At tick 90 the edited run has spilled 4.260 mL
less. At tick 91 it has spilled 7.072 mL more. By tick 180
(1.50 s) the excess is 666.119 mL.

Change the [continuation](../site/waterworks/edit.js). Detach both
contacts from tick 85, or let them respond to the changed water
using a [matching preparation](record_test.js). Without a choice
the replay stops just before the next push. History A drops the
earlier hoop pushes through tick 84. The recorded and detached
futures work with both histories.

Repeat history B with the recorded pushes and a 1 mg upper-layer
drop at tick 84. Use a 6 cm radius at (9.85, 4.85) m. The original
run sends 0.429 µg over the rim and the edit sends 0.718 µg.
[On finer grids](DEFORMATION.md#does-the-spill-comparison-survive)
much less dye goes over even as more water leaves.

For the interactive film serve the [earlier edition](../paper/README.md#older-calculations)
and open `/waterworks/` on that server.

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
solvers and limited slope tracer stay outside Freeboard and its
release worker.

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

When a depth profile matters, start both pools before the gesture.
A saved pair of half averages cannot recover the missing profile.
For comparison, sum volumes, momenta and dye masses over matching
regions before forming velocities and concentrations. Check the
initial fields and one common interval first. In a longer run record
the accepted steps and the date reached. Keep opposing transfers
separate even when their sum vanishes.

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

This prepares the [moving hand and hoop](pool.js)
to tick 72 at 120 Hz, saves the water to a temporary file, reads it back
and runs 15 trials. The command checks the measured results as it goes.
The [original trial](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/outlet.mjs)
cited in `pool.js` lives in the lab edition.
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
  [bells at 1.620 and 1.630 m](excursion.ml)
  suffice to classify the 1.620 m crossing as early, late or absent.
  At 120 Hz delay the same water two ticks without swapping sweeps.
  The peak and both answers survive but the first crossing moves from
  0.841667 to 0.858333 s. A bell that stops at 0.85 s resolves this
  conflict. The checked table covers the listed trials.
* **Change the order.** At tick 73 start the same water twice. At
  1.636 m the answer changes with the direction of the first sweep.
  In ordinary play tick parity picks that direction. Here a change
  of launch date and a change of sweep order are separate choices.

For the clock comparison copy the five fields from one release on
the 192 × 96 grid. Start each clock at 0.60 s, sweep along the short
side first and stop at 1.50 s. Hide the dates while classifying the
runs, then check each answer against the full trace. The extra two
ticks in the delayed trial pass without a water step.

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
  contributes 0.234655 µg. Repeat both forwards. Double the release
  rate to 240 Hz. By the same deadline both water and dye readings
  are now zero.
* **Can a drop release clear water?** A sensor at lane 85 opens the
  rim. Lane 90 sends 30.760048 mL, containing zero trigger dye.
  Withhold the dose and compare the live gate with the recording.
  On the recorded openings mark the water at lane 90 instead.

To [refine the grid](refine.js), run `node waterworks/refine.js 1`
with Node 24, then repeat at scales 3 and 5. Prepare each grid afresh
with the contacts at 120 Hz. Keep the 1 cm disk and the three original
lanes fixed in metres. Each run gives a common release rate of 1200 Hz
alongside rates scaled with the grid. Compare the same piece of
wall at 0.65 and 0.70 s before attributing a difference to the grid.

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
The [Impulse checks](#remove-a-push) compare all eight runs, every
tick and the transported tips against uninterrupted playback.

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
fields follow in row order. The [worker](worker.js) checks the revision before
replay. Its digest covers fourteen files, including `dose.js`, `dye.js`
and `transfers.js` in [site/waterworks](../site/waterworks/).
For a mismatched snapshot use the checkout that saved it, or prepare
fresh water with the new solver. A program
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
