# Freeboard

[Open the pool](https://protonk.github.io/a-pulso/freeboard/). Drag across
the water, lift and watch the reflection. Try the reverse stroke as
the wave comes back. Each stroke can leave the deck dry on its own,
yet together they can send water over the wall.

A quick tap makes a ripple. Up to two fingers can push at once.
They share a reserve of impulse and work. Holding still lets it
recover. With the canvas focused, an arrow key makes a stroke through
the centre. **Reset** refills the pool.

To play locally, run the following command from the repository root
and open [Freeboard](http://127.0.0.1:8000/freeboard/) in a WebGL 2 browser.

~~~sh
python3 -m http.server 8000 --bind 127.0.0.1 --directory site
~~~

## Catch the reflection

[The return test](check.mjs) pushes along the centre line from
$y=4$ to $y=1$ metres in 0.32 seconds. It repeats the path in reverse,
timing the second push from the **start** of the first.

| Delay | Litres over the wall by 3.5 seconds |
| ---: | ---: |
| 0.75 s | 0 |
| 1.35 s | 8.618 |
| 1.75 s | 0 |

These numbers describe the player at 120 ticks per second. Halving
the tick reduces the middle reading to 3.507 L. The [stress comparison](stress.md)
tests the effect of changing the time step and the way momentum
crosses a cell face.

## What moves

[The solver](../../site/freeboard/fluid.js) keeps depth and two
horizontal currents in each of 192 × 96 cells. It alternates sweep
directions and takes shorter steps when necessary. For mixing it fits
two cosines to the upper and lower half averages. They decay at
different rates. Even when both averages point forward, the fitted
surface can run backward. The [Lean guide](../Water/README.md)
follows the formulas into the player.

[Each white stroke](../../site/freeboard/traces.js) carries two
tip positions. Each tip moves with the local surface current.
The renderer joins them afresh. A speck released at their midpoint
can leave that midpoint. The marks carry no water or momentum.

[Runoff](../../site/freeboard/runoff.js) collects water crossing
each face of the rim during a tick into a packet. The packet takes
volume and horizontal momentum to the deck. The renderer draws
[sheets and drops](../../site/freeboard/sheets.js) between nearby
paths. Only packets determine the deposits.

## Maintained checks

Start with `node examples/freeboard/check.mjs` from the repository root
using Node 24. Each script runs independently.

| Script | What it checks |
| --- | --- |
| [check.mjs](check.mjs) | Returning waves, rim samples, water balance and sustained play |
| [contact.mjs](contact.mjs) | Picking the moving surface, taps, drags and simultaneous contacts |
| [layers.mjs](layers.mjs) | Fluxes and three continuations of the same release |
| [flight.mjs](flight.mjs) | Packet travel and landing at the deck |
| [traces.mjs](traces.mjs) | Surface reversals, local mixing and the independently moving speck |
| [hoop.mjs](hoop.mjs) | Torque, work and the powered hoop released after braking |
| [stress.mjs](stress.mjs) | Collision, depth resolution and return stroke controls |
| [ace.mjs](ace.mjs) | The separate [fourteenth card](../../site/ace/) example in §1.42 |

With Playwright and its Chromium installed, `node examples/freeboard/browser.cjs`
also checks the full player, embedded figure and snapshot preview.
For the earlier experiments and their controls, use the
[lab edition at 30e34ed](../../paper/README.md#older-calculations).
