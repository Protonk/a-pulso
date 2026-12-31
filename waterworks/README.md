# Waterworks

**How high can we set the rim and still hear a spill?** Take the water
from [Freeboard](https://protonk.github.io/a-pulso/freeboard/) in the
middle of a gesture. Lift the hand and remove the hoop. A bell can hear
the water at the wall. Give the experiment only yes or no answers and
see how closely it can find the dividing height.

This is the first [Excursion experiment](../WATERWORKS-PLAN.md#which-water-gets-out-first).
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

Use the wrapped Dune library `waterworks` in this project. The two public
interfaces are [Trial](trial.mli) and [Instrument](instrument.mli).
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

To bring your own ordinary pool from a Deno program, call
[`capture(pool)`](pool.js) **between ticks**. For a file that OCaml
can load, write the result of `await releaseBytes(pool)` from
[worker.js](worker.js). The latter needs read access to the worker
directory and the Freeboard sources. The original pool can keep playing.
This copy supports detached water only. The new boundary is an explicit
input to each trial.

A snapshot takes 737,376 bytes. Its 96-byte header gives the format,
a digest of the solver and adapter sources, the grid, tick, rate,
next sweep and cumulative volume out. Five little-endian binary64
fields follow in row order. The worker checks the revision before
replay. Run it from the same sources or prepare fresh water. A program
running elsewhere can set `WATERWORKS_WORKER` to the absolute path
of `worker.js` in its checkout.

Each batch uses one local Deno process. The OCaml caller keeps all
results in memory. Wall heights alone cost 4,608 bytes per accepted
step, with 110 such steps in the original 120 Hz release. Use smaller
batches for longer searches. A budgeted stop is reproducible. A failed
worker or malformed record raises an error and supplies no verdict.
