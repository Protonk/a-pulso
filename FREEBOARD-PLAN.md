# Closing the Freeboard gap

**What is the highest rim over which this water will spill if we leave it alone?**

The [paper](PAPER-PLAN.md#the-question-that-holds-the-paper-together)
asks what becomes of a state when we turn the force off. In
[Freeboard](https://protonk.github.io/a-pulso/freeboard/) we can lift
our hands and watch one answer. We want to return to that instant,
try many futures and see how much of the answer we can trust.

## Start from a tick in ordinary play

Build a private model space in the [workshop](site/freeboard/workshop.js).
First check that the forced run reached the requested tick. If it
stopped short, show where it stopped. There is no state at the
requested date from which to start the experiment.

Park the player with everything needed to resume. Copy the water into
the [ordinary solver](site/freeboard/fluid.js). Keep the depth and
all four momentum fields in every cell, the bed, the clock and which
way the next sweep goes. Lift both hands, cancel pending strokes and
detach the hoop. A hoop left to turn freely would still push the water.
Keep pressure, transport, mixing and the walls.

Save several dates in a single stroke. At each date ask what would
happen over the next second if we let go. Can a player raise the
surface under a hand while lowering the greatest height the wave
will reach at the wall?

## Choose the rim after seeing the wave

Pick a positive number of ticks. Seal all four walls. After each accepted
pair of sweeps read every wall cell where the outlet would be tested.
In `afterTransport` add the accepted step length to the running
time. Keep the greatest depth $M$, its place and its date. Measure
the launch separately. The first outlet test comes **after** the
first pair of sweeps.

Choose a uniform rim height $C$ above the floor. Restart the saved
water with the ordinary outlet. The rim enters only in the spill
step. Until a depth strictly exceeds $C$, the two runs make the
same updates. The first such reading therefore gives the first
spill. For positive depths and steps in exact arithmetic the test
is $C < M$. At $C = M$ the water touches the rim and none leaves.
There is a dividing height and no highest spilling rim. Test
equality with the unrounded peak from that clock.

The test concerns the sampled dates. [A short spill](examples/freeboard/wall.md#did-we-miss-a-spill)
can fit between samples. If a run stops early,
keep the last date reached and any spill already seen. A dry prefix
cannot settle the rest of the interval. Report volume through the
requested time only for a run that reached it.

## Try tick 72

Take the [moving hand and hoop trial at f21c336](https://github.com/Protonk/a-pulso/blob/f21c336b48d10dec609011a05501d0614ea4dd20/examples/freeboard/outlet.mjs)
through 72 ticks at 120 Hz. At 0.60 s the highest water at the wall
is still 63.64 mm below the ordinary rim. Detach both contacts.
For each rate `hz` use `new Pool(C, 1 / hz)` on the same
192 × 96 grid. Copy `h`, `mx`, `my`, `sx`, `sy` from that one
preparation. Set `tick` to `0.60 * hz`. All four clocks sweep across
the short side first. Run to 1.50 s, using `Infinity` for the sealed rim.

| Ticks per second | Sealed peak (m) | Spill at 1.460 m (L) | Spill at 1.620 m (mL) |
| ---: | ---: | ---: | ---: |
| 120 | 1.635221 | 13.59356 | 29.23 |
| 240 | 1.622505 | 11.54589 | 0.474 |
| 480 | 1.616996 | 10.67888 | 0 |
| 960 | 1.614401 | 10.27754 | 0 |

We chose 1.620 m after seeing the sealed peaks. Between 240 and
480 Hz the answer changes from just under half a millilitre to none.
Repeat with the other sweep order. Check the first wet date against
the sealed record and measure volume in the open run itself.

## What should count as a blowup warning?

In the [sealed linear strip](examples/freeboard/sealed.md) start with
a level surface. Scale every launch speed and the rim height above rest
by the same positive factor. The wave meets the line at the same date even as
its energy tends to zero. An overtopping alarm alone tells us very
little about concentration.

### Does a peak sharpen after the lift?

Start the ordinary `Pool` from rest without a hoop. Try the opposing
[strokes](examples/freeboard/crests.mjs) lasting 0.2 s and, separately,
the [corner throw](examples/freeboard/outlet.mjs) lasting 0.45 s.
For each quiet partner travel one hundredth as far from the same
start in the same time. Speed changes the hand's footprint too.
Keep the ordinary shared reserve and its recovery rule. It holds
6.5 absolute impulse and 3.3 positive work per unit density.
Record `totalImpulse` and `totalSupplied`.

Through 1.5 s sample after each accepted substep in `afterMix`.
For each cell take the largest magnitude of the difference in upper
velocity across an edge divided by cell width. Locate the peak in space and time.
Measure area and duration above half that peak and energy within
10 cm of it. Can a patch sharpen while total energy falls?

Halve the 120 Hz tick twice on the ordinary grid. Use the
[grid hook](examples/freeboard/refine.mjs) at scales 1, 3 and 5
with 600 ticks per second for a separate spatial check. Then refine
both together at 240, 720 and 1200 Hz respectively to hold the
resting Courant number fixed. Record any extra subdivisions.
Compare 32-bit and 64-bit storage in
both live and scratch fields, keeping double arithmetic. A growing
peak confined to one cell remains unresolved.

Count discharge by face and compare `mass + escaped` with each
run's initial inventory. Record the last accepted state before
any invalid depth, nonfinite value or stalled clock. A spill can
occur on a completed run. The question of blowup in the
three-dimensional equations remains open.

Vary the delay and angle of the two strokes. Look for the largest
gradient left **after** both hands lift at a given work budget.
Keep the strongest cases for another grid to try.
A promising peak should persist at comparable places and dates
and occupy more cells as the grid improves. Save the quiet runs
alongside it. These are tests of a two-layer numerical model.

## Which intervention did we keep?

From one saved state allow three continuations.

* **Free evolution.** Disconnect every contact. Measure the dividing
  height and whether a peak sharpens after release.
* **Prescribed impulses.** Record the actual additions to `mx`, `my`,
  `sx` and `sy` by cell, date, contact and order. Start with the same
  grid. Use the [hand experiment](site/freeboard/exterior.js) as a
  precedent. Apply the recorded additions once at each original date
  and recompute their work on the receiving currents.
* **Prescribed motion.** Repeat the hand path and motor commands.
  Let the water determine the impulses and the free rotor's motion.

Test impulse replay in the moving trial from rest. At the start
of each 120 Hz tick, apply the hoop's additions first, then the
hand's. A subdivision adds no new impulse. Check all five water fields and cumulative
spill at every tick. In a local replay at f21c336 these matched
exactly. Omitting just the hand's additions at tick 84 (0.70 s)
and keeping every later addition changed the volume at 1.50 s
from 2.811 to 3.477 L. The recorded hoop impulses act as external
inputs on the edited branch. A live free rotor could respond differently.

## When can someone try it?

First make tick 72 reproducible in the [console workshop](examples/freeboard/toys.md).
Let a person pin a date in their own run, choose the duration,
move a rim against the sealed record and request an open replay.
Mark where the wall was read and which branch supplied the reading.
A future computed from a saved tick belongs to that branch alone.

Check that closing the experiment returns the parked game unaltered.
Measure time and memory for repeated branches during sustained play.
Keep long runs off the animation loop. Compare any change to ordinary
play with the current pool on both the quiet and the hard trials.
