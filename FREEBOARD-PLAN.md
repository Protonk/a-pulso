# Waterworks experiments

The [Waterworks plan](WATERWORKS-PLAN.md) sets out what to build and
how to check it. This notebook keeps the preparations, measurements,
derivations and further experiments together.

In [Freeboard](https://protonk.github.io/a-pulso/freeboard/) we start
with what a player can feel and do. The model governs what happens.
In **Waterworks** we start with an experiment. What can we change?
What may the observer learn? Which two histories would make the
instrument give the same reading when the answers differ?

[Run Excursion](waterworks/), [follow a drop](waterworks/README.md#follow-a-drop)
or [open Impulse](https://protonk.github.io/a-pulso/waterworks/) outside
ordinary play. Keep the ordinary pool as a control. The readings below
are from local trials.

| Tank | What stays fixed? | How do we use it? |
| --- | --- | --- |
| [Excursion](#excursions) | The water at release, with all contacts detached | Set a boundary, listen for a spill and trace its sources. A program can run the whole search without a picture. |
| [Impulse](#history) | The other recorded pushes in the chosen history and future | Scrub the [film](site/waterworks/) and remove a push. |
| [Motion](#rules) | The gesture and motor commands | Change one rule and compare the resulting forces. Run it from code. |

Share a way to [record and check experiments](#one-model-three-tanks)
and a [bottle of contrast dye](#a-bottle-of-contrast-dye). Only the
Impulse tank needs a player interface. Start with the
[two bells](#what-did-the-instrument-settle) and the
[first checks for each tank](#what-to-build-first).

The [paper](PAPER-PLAN.md#the-question-that-holds-the-paper-together)
asks what becomes of a state when we turn the force off. First check
that the forced run reached the requested tick. If it stopped short,
show where it stopped. There is no state at the requested date from
which to start the experiment.

When a preparation comes from play, park the game with everything
needed to resume. Also accept preparations made entirely in code.
Compare branches by simulated time. Record the requested horizon and
the last date actually reached independently of any bell or spill.

Try one question across all three. **Did the water under my hand go
over the rim, or did the wave send other water out ahead of it?**
Find a spill in Excursion. Go back before the stroke and label a patch
of water. In Impulse remove the push. In Motion repeat the gesture
with a different rule. Compare the fraction of that dose recovered at
the same outlets by the same date. Keep [where the water came from](#which-water-supplied-this-spill)
separate from which earlier action changed the spill.

For global regularity and the moving annulus, see the
[periodic equations](#further-experiments-with-the-periodic-equations).

## Excursions

**What is the highest rim over which this water will spill if we leave it alone?**

Release the water in the middle of a stroke. Give the **Excursion
tank** a height and one second to run. A bell is a yes or no
observation. The experiment can withhold even the time it rang.
How closely can we bracket the answer by replaying that second
without a single height reading? Now give the water a way out.
**Which water went over?**

### Start from a tick in ordinary play

Take a saved state from code or the [workshop](site/freeboard/workshop.js).
Copy it into the [ordinary solver](site/freeboard/fluid.js). Keep the depth and
all four momentum fields in every cell, the bed, the clock and which
way the next sweep goes. Lift both hands, cancel pending strokes and
detach the hoop. A hoop left to turn freely would still push the water.
Keep pressure, transport, mixing and the walls.

Save several dates in a single stroke. At each date ask what would
happen over the next second if we let go. Can a player raise the
surface under a hand while lowering the greatest height the wave
will reach at the wall?

### Search by ear

Seal all four walls. Listen on every face for one or more ticks.
Ring at the first eligible sample strictly above the setting.
Return **yes** on a ring, **no** on completed silence and **unknown**
if the record runs out first. Try a higher setting after yes, a lower
one after no. Halve the gap between a yes and a no. Unknown moves
neither end. A bell changes no water.

For the check, read the wall cells in `afterTransport` after each
accepted pair of sweeps, just before the outlet acts. Date the test
by adding the accepted step lengths so far to the start of the tick.
Count ties together.
Keep the greatest depth $M$, its places and dates behind the test.
Measure the launch separately. A wall cell already above the setting
can fall below it before the **first** test.

Choose a uniform rim height $C$ above the floor. Restart the saved
water with the ordinary outlet. The rim enters only in the spill
step. Until a depth strictly exceeds $C$, the two runs make the
same updates. The first such reading therefore gives the first
spill. For positive depths and steps in exact arithmetic the test
is $C < M$. At $C = M$ the water touches the rim and none leaves.
There is a dividing height and no highest spilling rim. Test
equality with the unrounded peak from that clock.

Ringing at $L$ and silence at $U$ put $M$ in $(L,U]$. Each answered
midpoint query halves that interval. A finite bracket alone cannot
tell us where the peak occurred or how many faces tied.

Walk the rim up through the same history. At a low setting the
first crossing might come from the hand. At a higher one a later
reflection might be first. With a fixed, continuously armed rim,
the first crossing can occur only at a new record height. To find
a smaller wave behind a larger one, change when or where we listen.
Narrow the time window and the stretch of wall separately. Then
replay from the chosen earlier tick with a real outlet. Repeat
after changing one earlier push and saving the new release state.

### Change the listener

* **Fixed.** Keep one height. **Armed.** Listen only after a chosen
  date. Count the first eligible excess even if the rise began earlier.
* **Floating.** Follow a slow local level plus a margin. Start the
  level at launch depth. Test first, then move it towards the sampled
  depth by the fraction $1-e^{-\Delta t/\tau}$ with $\tau>0$.
* **Refractory.** Go deaf for a chosen time after each ring.
  **Pursuing.** Raise the setting by a fixed increment after each
  excursion and wait for another. Count a stretch above the setting
  once, rearming after a sample at or below it.
* **Dye selective.** Require both excess depth and a chosen minimum
  upper concentration on the same face at the same test.

Give every rule two uses. It can report a crossing without moving
water, or it can operate a gate. Muting a bell on an open outlet
still lets water out. A closed gate holds it back. Moving the rim
changes only the discharge setting. The wall stays put.
A sealed search predicts the first release only while the two
histories agree and the test covers every possible release. After
that, measure the open run. Only bisect a family whose yes answers
persist as the setting falls.

**How high can I put the rim and still hear from this water?**
Mark a patch before the split. Keep every outlet shut until a
face meets both the concentration test and the height test.
With a fixed concentration threshold, the samples passing the dye
test in the sealed record are independent of rim height. Search them
by height, then verify the first opening in the live run. This
question about a first opening differs from asking how much of
the original dose will eventually escape.

The test concerns the sampled dates. [A short spill](examples/freeboard/wall.md#did-we-miss-a-spill)
can fit between samples. If a run stops early,
keep the last date reached and any spill already seen. A dry prefix
cannot settle the rest of the interval. Report volume through the
requested time only for a run that reached it.

### Try tick 72

From the repository root run `dune exec --root waterworks ./excursion.exe`.
The [instructions](waterworks/) include how to save a release and
replay it in a fresh process.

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
The experiment checks the first wet date and all tied faces against
the sealed record and measures volume in the open run itself.

**What changes if we start a tick later?** At 120 Hz, launch the
same five fields at tick 73. Keep the first sweep along the short
side. Then repeat from 73, starting along the long side as ordinary
play would on an odd tick. Both reach 1.620 m at exactly 0.85 s.
The sealed peaks are 1.635221 and 1.636545 m respectively. A 1.636 m
bell hears only the second run. Give the clock and the sweep order
separate controls so that moving the date can leave the water alone.

### Which water went over?

At 120 Hz the ordinary rim first spills at 0.650 s. Three right-wall
lanes, 64 through 66 counting from zero, release 0.807149 mL together.
The sealed peak comes later, at 0.875 s on both faces of the near
right corner. Select each corner face separately in the open run.
Record each `send` before packet merging. The two faces share
one upper layer and refill once.

Trace those three sends [back to tick 72](#which-water-supplied-this-spill).
At release put 1 mg in a disk of radius 1 cm centred on the upper
cell where the hand stopped, column 182, row 86. Repeat at (191, 65).
The [donor rule](#what-moves-the-dye) predicts zero and 0.234655
micrograms recovered. The six ticks contain eight accepted sweep
pairs. Each moves dye at most one column. The first dose is nine
columns away. [Forward and backward calculations](waterworks/contrast.ml)
agree on these transfers. This checks the accounting.

#### Does the same drop reach the cup?

Run `node waterworks/refine.js 1`, then repeat with `3` and `5`
using Node 24. [This check](waterworks/refine.js) changes the grid
in memory. Prepare the gesture and hoop again on each grid, keeping
their clock at 120 Hz and allowing the water to subdivide each tick.
At 0.60 s detach both, keep the first sweep along the short side and
vary the release clock. Use the 1.460 m rim throughout. Fix the
1 mg upper disk at the original wall cell centre with a 1 cm radius.
Collect the same physical span of wall, three original cells wide.

| Grid | Release Hz | Water by 0.650 s (mL) | Dye by 0.650 s (µg) | Water by 0.700 s (mL) | Dye by 0.700 s (µg) |
| --- | ---: | ---: | ---: | ---: | ---: |
| 192 × 96 | 120 | 0.807149 | 0.234655 | 8.074340 | 1.486743 |
| 192 × 96 | 240 | 0 | 0 | 0.904494 | 0.107830 |
| 192 × 96 | 1200 | 0 | 0 | 0 | 0 |
| 576 × 288 | 360 | 20.868955 | 1.196033 | 85.951841 | 6.874611 |
| 576 × 288 | 720 | 15.966496 | 0.886950 | 68.956770 | 5.387468 |
| 576 × 288 | 1200 | 14.223082 | 0.779414 | 62.962497 | 4.877731 |
| 960 × 480 | 600 | 28.176325 | 0.537107 | 113.314536 | 3.821158 |
| 960 × 480 | 1200 | 24.056382 | 0.445194 | 99.002944 | 3.235570 |

At 1200 Hz the finest grid sends **more water and less dye** than
the middle grid by both deadlines. The coarsest misses the cup.
Changing the grid changes the preparation, flow, discharge and
numerical mixing together. The recovered mass remains unresolved.
Use the [uniform sweep](#what-would-persuade-us) to isolate spreading.

#### Two rows with prescribed pushes

**Which push would you leave out?** Start with `new Pool(1.09)`
at 120 Hz. Set `my` to 0.5 across the far row (row 0). Give row 0
a push of $+0.08$ and row 1 a push of $-0.25$. For each push add
its value to `my` and $\sqrt 2-1$ times that value to `sy` in every
cell of the row. Mark both layers of row 1. Predict how much colour
will cross the far wall in one tick and how much water each removal
will save. Then try both removals together.

| Prescribed pushes kept | Both | Row 0 | Row 1 | Neither |
| --- | ---: | ---: | ---: | ---: |
| Measured far-wall spill (mL) | 30.688 | 0 | 142.075 | 0 |

For total push $d$, the two layer rates from row 0 to row 1 are
$(0.5+d\pm(\sqrt 2-1)d)/4$. Both are positive in every trial.
Row 1 supplies none of this spill. Its push slows the departure
of water from row 0 enough to cause the spill. Removing the other
push loses an extra 111.39 mL. The two savings do not add.
This tests prescribed impulses on adjacent rows in one sweep pair.

#### Two strokes at the ordinary rim

We searched for [two strokes](waterworks/gestures_test.js) that fill
one cup together and leave it dry separately. Start at rest with
the 1.460 m rim and no hoop. At $x=5$ m move the first hand from
$y=2.25$ to $1.05$ m over 0–0.15 s and the second from $0.85$ to
$0.08$ m over 0.15–0.25 s. The paths come within 20 cm. Their force
footprints can overlap. Mark a 6 cm radius upper disk with 1 mg
at time zero, first at the starting point and separately beside the
rim at $(5,0.08)$. Collect far lanes 93–98 through one third of a second.

| Hz | Both strokes (mL) | Either alone (mL) | First mark (mg) | Rim mark (mg) |
| ---: | ---: | ---: | ---: | ---: |
| 120 | 87.319 | 0 | 0 | 0.00303501 |
| 240 | 67.144 | 0 | 4.29 × 10⁻³¹ | 0.00233681 |
| 480 | 56.145 | 0 | 1.84 × 10⁻²⁸ | 0.00195864 |

At 120 Hz the nearest marked row is 42. In 40 accepted pairs that
water cannot reach row 0. The faster clocks permit a tiny tail.
This statement covers only the marked disk. Replay all the recorded
pushes in order and the five fields and escaped volume agree exactly.
Remove the first stroke while replaying the second's original pushes
and the cup stays dry at all three rates. Letting the second hand
respond to the changed water also leaves it dry.

#### Can a drop release clear water?

Start at rest at 1.12 m.
Mark the upper water at far lane 85. Seal the first tick. If that
lane reads positive dye, set the whole rim to 1.00 m for tick two.
Otherwise keep it sealed.
Collect only lane 90. At 120 Hz the open setting sent 30.760 mL
there, with zero trigger dye in the cup. Mark the upper half of
lane 90 at 1 mg/L on the recorded openings and recover 0.030760 mg.
Withhold the first drop. A live gate
stays closed. Replaying its recorded setting still fills the cup.

**Try to fool the dye bell.** Start at rest at 1.12 m with a 1.00 m
rim, clear water above and 1 mg/L below. Listen at far lane 85 for
at least 0.005 mg/L in the upper layer. A sealed run stays silent.
At 120 Hz the open pool spills clear water at the first test.
Refilling from below brings dye up. The second test should ring.

Reverse the colours. Listen only on test two for a spill carrying
at least 0.995 mg/L. At rims of 1.00, 1.10 and 1.12 m the
[transfer rule](#what-moves-the-dye) predicts 0.98907 mg/L,
0.99929 mg/L and no spill. The lowest rim dilutes the second spill
enough to silence the bell. Bisection fails here.

**Let the rim move.** Record the rule, its initial state and each
dated setting. After an edit either replay the settings or run the
rule on the new water. Test this with an initial 1.00 m rim. At
each test use the depth at lane 85 before discharge to set the rim
for the **next** test. Compare this live rule with replaying the
settings from the sealed run, holding each until the next recorded date.
Both open runs spill at the first test. At the third, only the
live rule spills at lane 85.

### Can you ring the inside while the outside stays silent?

Hang a vertical curtain along interior cell faces. During a short
window sum the [water crossing](#what-moves-the-dye) in each
direction separately in each layer. Ring when one total exceeds
the chosen volume. For simultaneous counterflow require opposite
signs on the same face in the same accepted sweep.

For a one-tick check use `const p = new Pool(); p.sy.fill(0.192);`
and span columns 84 through 107 at $y=2.5$ m. On the first sweep
one litre crosses each way in opposing layers. Set the curtain
to half a litre. Both [bells](waterworks/trial.mli) ring. The net
volume is zero and the rim stays dry. Centre a 1 mg disk of radius
1 cm on the line in column 96. Half starts on each side. In the
upper layer 13.714286 µg crosses toward increasing $y$. Try the lower
layer alone and the same amount crosses the other way.

### What should count as a blowup warning?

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

## History

**Can removing one push make more water spill?**

[Open Impulse](https://protonk.github.io/a-pulso/waterworks/) at the
start of the second stroke. The [browser recorder](site/waterworks/record.js)
runs the moving trial from rest. It keeps the additions to `mx`, `my`,
`sx` and `sy` by tick, contact and cell, including repeated visits
in their original order. The [replay](site/waterworks/replay.js)
disconnects the contacts and applies those additions to the ordinary
pool. When both act at the start of a 120 Hz tick the hoop goes
first, then the hand. A subdivision adds no new impulse.

In the [intact replay](waterworks/record_test.js) all five water fields
and cumulative spill match the moving trial exactly at every tick.
Omitting just the hand's additions at tick 84 (0.70 s) and keeping
every later addition changes the total at 1.50 s from 2.811 to
3.477 L. The recorded hoop impulses act as external inputs on the
edited branch. A live free rotor could respond differently.

### The time traveller

In the [historygram](site/waterworks/history.js) beneath the film,
one bar is one push, the whole bundle of impulses a contact delivered
in one tick. Its height is the sum of the lengths of the horizontal
momentum increments times cell area. The hand and hoop share a scale.
Each bar's label gives the contact, tick, time and impulse. Quiet
intervals are blank. The magnitudes alone cannot replay a push.

Tap a bar or use the arrow keys to move between ticks and rows.
Use **Zoom** to pick a single bar on a phone. In the
[picture](site/waterworks/picture.js), gold marks hand cells and mint
marks hoop cells. The outline picks out the selection. Thin contours
mark each 25 mm of rise or fall from rest. The white strokes join
that run's own [transported tips](site/freeboard/traces.js).
Return to 0.70 s and select the hand.

### The instant after Remove

Press **Remove push**. The strip outlines the missing bar and leaves
the future blank. The [edit](site/waterworks/edit.js) stops **before**
the first action that depends on the choice, even if it comes later
in the same tick. Here the hoop has already acted at tick 84. Skip
the hand and advance the water to the next tick.

> **0.708333 s · Tick 85 · The hoop is about to push**
>
> Water out so far · **Kept** 90.616 mL · **Removed** 89.222 mL
>
> Both trials drive the hoop at π/3 rad/s. Which push comes next?
>
> Torque per unit density · **Recorded** 14.333394 · **Responding to this water** 14.347752
>
> **Repeat the old pushes** · **Let them respond** · **Take both out**

The two [hoop loads](examples/freeboard/toys.md#controls-and-units) preview
alternatives for **Removed**. The first is the torque of the original
push. The second was measured on the edited water. The choice applies
to both **Kept** and **Removed**.

* **Repeat the old pushes** plays the original additions in order.
  Only **Removed** skips the selected bars.
* **Let them respond** plays a separately prepared [pair](#what-if-we-repeat-the-motion).
  In one run the hand follows the original gesture. In the other it
  skips the selected part. Each run computes its own pushes from
  its water, reserve and rotor. The [worker](site/waterworks/projector.js)
  checks each column's ordered additions and exits up to the choice
  and all five water fields at that instant. With the original history
  it has a pair for the first push of the second stroke or that whole
  stroke. For another edit the film alone cannot supply the missing
  hand reserve or rotor history.
* **Take both out** detaches hand and hoop immediately in both runs.

Try **Whole second stroke** at the same hand bar. This removes 30
hand pushes, ticks 84 through 113. The hoop acts throughout the gap.
At **tick 85** choose whether to repeat the old pushes or let the
contacts respond. At tick 114 choose whether to continue that way
or take both out.

Before **Play**, predict whether removing one push will spill more
or less by 1.50 s, and by how much. Follow **Removed minus Kept**
in millilitres against time. Watch the zero line. For the single bar
at tick 84, both the recorded and responding comparisons still show
a saving at 0.75 s. By 1.50 s both show a loss. Try the other
choices against the same prediction.
**Restore** returns to the intact original film. The player allows
one edit at a time. A failed run leaves the last complete picture.

**Does a recorded push do the same work?** At tick 85 sum the
moments of the hoop's horizontal momentum increments about (7.9, 2.9) m,
multiply by cell area and divide by the tick length. Repeating the
push preserves its torque. Its signed work on the water depends on
the arriving currents. After advancing a replay to tick 86, compare
the original `film.frames[85][0].work` with `run.work[85][0]`,
recomputed on the receiving cells. These are local readings per
unit density.

| Hoop at tick 85 | Torque (m⁵/s²) | Work on water (m⁵/s²) |
| --- | ---: | ---: |
| Kept | 14.333394 | 0.054393 |
| Removed · recorded | 14.333394 | 0.054314 |
| Removed · responding | 14.347752 | 0.054367 |

### Two histories, two futures, one push

Try **Four corners**, borrowing [Knell’s fourth corner](https://protonk.github.io/knell/paper/square/)
and its [paired controls](https://github.com/Protonk/knell/blob/1e325f324f05231b490c1f8a292dc36099031957/site/paper/square/index.html).
Within **each** corner switch between **Kept** and **Removed** at
the same playhead and scale. That gives eight runs with one question
about the same push. Cover the totals and make a prediction.

Use the tick 84 hand push from the original recording in all four
corners. Start both rows with the first hand stroke. In A omit the
hoop impulses up to the push. In B keep them through the hoop
update just before the hand at tick 84. In **Alone** let the water
go on without further input. In **Rest of film** give both rows
the same recorded hand and hoop impulses from tick 85 on.

How many extra litres have left by 1.50 s if we remove the push?
Subtract the kept run from its own edited partner. These are local
measurements with the ordinary outlet at 120 Hz on the 192 × 96 grid.

| Before the push | Alone | Rest of film |
| --- | ---: | ---: |
| A · Hand only | +1.550 L | +0.981 L |
| B · Hand and hoop | +1.439 L | +0.666 L |

Start with B and the rest of the film. Step forward once. Removing
the push has saved 1.39 mL. When does the edited run first lose
more water? It happens at the end of tick 90, about 0.758 s.
Let the player find that date before showing the final difference.

**Can we get back to the same water?** The [replay tests](waterworks/impulse_test.js)
compare all eight runs with uninterrupted playback at every tick.
In a separate check of all eight we put 1 mg in the upper layer at
tick 78 and poured 1 mg into the lower layer over 12 ticks starting
at 86. Both disks had radius 6 cm at (9.5, 4.5) m. The second dose
can meet different water.

Seek back from tick 180 to 78 and advance again. At ticks 78, 84, 85,
90, 91, 114 and 180 all five fields, spill, dye and transported tips
matched sequential playback exactly. The replay saves every 15 ticks
and steps through the intervening ticks even if the display skips a frame.

## Rules

**What does the same motion do under a different rule?**

Make the **Motion tank** a callable experiment. Supply a preparation,
a hand path, motor commands, two versions of a rule and a stopping
date. Start both trials with the same water, hand reserve and rotor.
Leave the contacts live. Return the first difference, the impulse and
signed work at each contact, positive work charged, remaining reserve,
free rotor speed and spill by face. A run needs no canvas or pointer.

For a first comparison use the [moving trial](examples/freeboard/outlet.mjs).
Select `Pool` and `OutletPool`. Only the head used for discharge
changes. Check for agreement through the transport preceding the first
spill. Locate the first different send, then follow the changed water
into the next contact. At 120 Hz the two runs lost 2.811 and 2.532 L
respectively by 1.50 s.

### What if we repeat the motion?

Take the Impulse edit back to the moving trial. Skip the hand motion at
tick 84. Join the original path one tick into the second stroke,
one thirtieth of the way along it, and finish on schedule. Keep the
same motor commands and free the axle at 0.75 s. Recompute each
push from the arriving water and the hand's remaining reserve.
Save the resulting impulses as a new recording. The Impulse tank
can play it later.

Pause just before tick 85. In a third live run, give the edited hand
the unedited hand's `impulse` and `supplied` counters at that instant.
Leave the edited water alone. Resume ordinary recovery and charging.
Step once and compare what the same hand delivered.

| Moving trial at 120 Hz | Absolute hand impulse per unit density at tick 85 | Spill by 1.50 s |
| --- | ---: | ---: |
| Original motion | 0.05960 | 2.811 L |
| Skip tick 84, resume the path | 0.06555 | 3.105 L |
| Also restore the two counters once | 0.06054 | 3.413 L |
| Omit that push in the Impulse tank | 0.05960 | 3.477 L |

At the start of tick 85 the two edited live runs have identical
water, rotor and commands ahead. Do those data determine whether
more than 3.25 L will escape by 1.50 s? The two answers differ.
Record the hand's two counters as well and ask again on that pair.
Compare the fraction of a common earlier dose that escapes in each run.

### How long does the match last?

At `c6e7f7b` we ran the [six trials](WATERWORKS-PLAN.md#one-instant-three-futures)
from rest at 120 Hz. Use the ordinary moving trial and its recording.
Keep the hand push at tick 84 in one column and omit it in the other.
For Motion, skip the corresponding piece of the path as above. For
release, stop applying impulses in both columns just before tick 85.
Unedited impulse replay agreed with Motion in all five fields and
cumulative spill at each of 600 ticks. The two edited preparations
agree up to the start of tick 85. The table gives **removed minus
kept** in millilitres, with a positive sign for extra loss.

| Time (s) | Both out | Recorded pushes | Responding contacts |
| ---: | ---: | ---: | ---: |
| 0.708333 | −1.394 | −1.394 | −1.394 |
| 0.750000 | +27.523 | −4.260 | −3.770 |
| 0.758333 | +56.156 | +7.072 | +5.418 |
| 1.500000 | +1438.948 | +666.119 | +294.885 |

The six cumulative volumes stayed fixed through 5 s. The effect of
the edit depends on both the continuation and the observation date.

Extend the omission to ticks 84 and 85. In Motion rejoin the path
two thirtieths of the way along the stroke. At tick 85, compare
the [recorded and responding hoop](#the-instant-after-remove) before
either hand returns. The two loads differ even though the motor
still sets the speed. The two sets of additions differ in 531 cells
in each momentum field. By tick 86 the greatest depth difference is
0.0763 mm. By 1.50 s the edited film has lost 4.270 L and the live
skip 3.535 L.

Finally omit the entire second stroke, ticks 84 through 113, with
no other change to the motor or the first stroke. All 29 hoop pushes
from 85 through 113 differ. At the start of tick 114 the edited
film has lost 10.198928 L and Motion 10.194870 L. The largest depth
difference over the grid is 20.309 mm. A release here would start
from different water in the two trials.

### Which clock matters?

Keep the hand chords and motor decisions at 120 Hz. Vary the water
steps between contacts, applying each push once. Charge and recover
the reserve on the contact clock. Next hold the water steps fixed
where stable and sample the same path more often. Mark any extra
subdivisions. With both clocks fixed, switch just one water rule,
such as [the outlet law](examples/freeboard/outlet.mjs). Show its
equation and where the two runs first differ. Repeat each comparison
with the same dye dose.

## A bottle of contrast dye

The [Excursion bottle](waterworks/README.md#follow-a-drop) and the
[film](site/waterworks/) share the [dose](site/waterworks/dose.js)
and [transport](site/waterworks/dye.js) calculations. Both follow
dye through a bare pool up to its exit. The journey after the rim
remains to be built.

In every tank try a drop above two opposing currents. The upper half
can carry dye to the right while the lower half carries it to the
left. The net flow can be zero.

Add a dose to any experiment by date, position, radius in metres,
layer and mass in milligrams. A sustained pour specifies a rate and
a time interval. Integrate it over each tick. Apply each installment
once before contacts. In Impulse, pause, open [**Contrast dye**](site/waterworks/bottle.js)
and tap the pool to aim. Choose **Drop** or **Pour over 12 ticks**.
The pour spreads the entered mass over 0.10 s. Start it by tick 168
to finish by the end of the film. The dye row shows mass offered
each tick. Seeking restores dye with the water and replays only doses
due since the checkpoint.

Start with a uniform disk. For dose $M$ give each wet cell
$M$ times its overlap area divided by disk area. Leave any remainder
in the bottle and report it. A surface drop mixes immediately
through the upper half of each receiving cell. That is the
finest vertical placement this model supports. Offer a lower injection
as a separate control. Label it as such.

Store dye mass separately in each half of each cell. Divide by its
water volume in litres to read mg/L. Assume a dilute passive tracer
with negligible volume, buoyancy and momentum. It cannot change the
clock or the hand's reserve directly. Settling, buoyant plumes and
stirring by a real jet lie outside this first model.

**A gate can make a passive tracer matter to the water.** If a gate
reads the dye, changing a dose can change an opening, hence the
subsequent flow. For a source check, hold the gate actions fixed
or use a second tracer invisible to the gate. For a live intervention,
recompute the decisions and the water together.

Record upper and lower concentrations and the delivered and recovered
masses separately. A bell can use these without revealing them.
The [film](site/waterworks/picture.js) shows the selected layer on
a common scale from 0 to 0.020 mg/L. A dark dot marks each cell
above the limit. The concentration uses that half-column's actual
volume. The white strokes carry no dye.

### What moves the dye?

In each [sweep](site/freeboard/fluid.js) use the actual face values
`mass` and `contrast`. The upper and lower volume rates per unit
width are $(\mathrm{mass}\pm\mathrm{contrast})/2$ respectively.
For each sign, multiply the volume crossing in litres by the concentration
on the side it leaves at the start of the sweep. Subtract and add
that same mass once. Keep both sweep inputs, including the intermediate
state. The existing `extra` path uses only the net flux and would miss
the opposing currents. Discard trial transfers on a rejected step.

Check both outgoing faces together against the layer’s starting
volume. For depth $h$, face speeds $a,b$ and doubled layer momentum
$p=m\pm s$, the [ordinary fluxes](examples/Water/Sweep.lean) send
at most $(ah-p)/4$ left and $(bh+p)/4$ right per unit width.
Add them and use $\max(a,b)\,\Delta t/\Delta x\le0.76$. At most
76% of the starting $h/2$ can leave in that sweep. If another rule
overspends, stop the dye reading at the last valid state and flag
the donor. Never clip the dye or change the water to make it fit.

If the provisional depths are $(H+e)/2$ and $(H-e)/2$, move $|e|/2$
of depth at the thicker layer's provisional concentration to restore
equal halves after each sweep. At a spill, remove dye at the upper
concentration. Count both faces of a corner together before refilling
half the loss from below at the lower concentration.
Add the dye masses when [packets](site/freeboard/runoff.js) merge.
At landing, follow the water transfers on the ground, including the
pinned film. Clear the landed packet. In a pool without runoff,
count the dye at the exit instead.

Keep explicit dye diffusion and unresolved vertical stirring out of
the [deformation trials](waterworks/DEFORMATION.md). Each half mixes
internally as it receives water. Track how much contrast that
approximation erases. Velocity damping alone moves no dye.

Test the exchange itself by rotating two opposing strains. Restoring
equal halves after each axis can put nearly a fifth of an upper dose
below in a quarter second, even when the four face volumes balance
in each half. The [experimental pool](waterworks/joint.js) combines
the faces before moving water, momentum and dye between halves.
Test its [first acceleration](waterworks/rotation_test.js) as well as
its dye. Two choices of stress can both agree across angles while
disagreeing on the amount transferred. At a mirror, [measure the wall
reaction separately](waterworks/TURN.md#what-happens-at-the-actual-pool-wall).
The [four-cell experiment](waterworks/mirror.ml) distinguishes
motion of a disk inside a single cell from the mass in that cell.

### What would persuade us?

* Check a motionless patch in level water, uniform concentration on moving water,
  counterflow, a split tick, a rejected step and a corner emptying the
  entire upper half. With no new source, mixtures stay within the
  range of their donors. With the same gate actions, compare all five
  water fields, steps, contacts and spill tick for tick with the undyed run.
* Balance the delivered mass against pool, coping, air and ground, or
  against pool and cumulative exits in a bare pool. Report residuals
  and any negative mass. Never count an exit again as a packet.
* In a sealed run after dosing, track $\sum V c^2$ for volumes $V$ and
  concentrations $c$. Mixing shares $v_i$ into a mean $c$ loses exactly
  $\sum_i v_i(c_i-c)^2$ from that sum. Report losses separately for
  sweeps and vertical exchange. Test the sweep alone in a uniform
  periodic current. Compare a smooth patch's centre, width and
  contrast with an exact shift. In the [compact patch test](waterworks/dye_test.js)
  the two ends stay clear, so one sweep agrees with a periodic row.
  The centre moves exactly a quarter cell. The variance grows by
  $3/16$ cell² where exact translation would leave it unchanged.
  Repeat the hard and quiet trials with fixed physical footprints on
  finer grids and clocks. Report how much the recovered mass changes.
  Mark a difference between branches as unresolved if refinement
  changes it by as much as the effect itself.

### Which water supplied this spill?

Select a stretch of rim and a time interval. Return to an earlier
stroke. For each cell and layer compute the fraction of its water that
will leave there during that interval on this run. Try equal doses
at two sites with very different fractions. Predict both recovered
masses before replaying. The resulting table can also colour a frame
of the Impulse film.

Use the ordinary donor on a fixed water history. The
[limited slope trial](waterworks/mixture_test.js) changes its weights
when doses are combined, even at zero explicit diffusion. For the
ordinary donor write each accepted transfer as $d'=P d$ on dye masses.
Column $j$ distributes one donor's water among destinations,
including what stays. Keep exits by
face and date as absorbing bins before any packet merging.
Start with ones on the chosen exits and zeros elsewhere. Apply $P^\top$
in reverse order, including refill and both sweeps. Recompute these
fractions from checkpoints. The water never runs backwards.

All weights must lie in $[0,1]$. Selecting all destinations must return
ones on wet donors. Multiply the weights by the earlier water volumes
and sum to recover the selected spill volume. Dot each dose with the
weights at its own date and sum to match a forward dye measurement.
This describes the numerical mixture. It gives no individual paths.
Recompute the weights if a push, outlet or gate decision changes.

<details>
<summary>A check that catches a drop applied one step early</summary>

Test the transfers in isolation. Mirror the ends of a two-cell row
with $h=1$, mean momentum zero, shear momentum one and
$\Delta t/\Delta x=1/8$. The interior layer fluxes are $+1/2$ and
$-1/2$. Put mass $d_0$ into the upper left half. After one sweep and
equalization the upper and lower right halves hold $d_0/9$ and
$d_0/72$. Add mass $d_1$ to the lower right half now.

Apply two corner spills on the right, each removing half the then
upper volume, split equally between faces. Select one face across
both spills. Its weights just before the first spill are $3/8$ on
the upper right and $1/16$ on the lower right. Expect
$49d_0/1152+d_1/16$. Dosing before the sweep changes the second
coefficient to $7/128$ even though the mass budget still closes.

</details>

## One model, three tanks

Use **native OCaml** for the Excursion and Motion experiments.
The [first library](waterworks/) exposes [preparations and releases](waterworks/trial.mli),
[instruments and finite checks](waterworks/instrument.mli) and [the bottle](waterworks/bottle.mli).
The command line experiment is one client. The [Impulse film](site/waterworks/)
runs independently in browser JavaScript.

For the first version, have OCaml send a batch of trials to a local
Deno process running [Freeboard's solver](site/freeboard/fluid.js).
Keep the water steps, hand, rotor and discharge in one place. A
passive listener can read accepted samples afterwards. A live gate
must act inside the step before discharge. Send its rule and parameters
up front and save the decisions. Test the rule against an independent
OCaml reading of the same inputs. Measure the cost of recording and
replay before deciding how much to move into native code.

The [Lean generator](examples/EmitWater.lean) supplies arithmetic.
Generating those expressions for OCaml would still leave the clocks,
sweeps, contacts and rounding to check. Keep the ordinary solver
available for every comparison.

### What crosses between tanks?

Give these inputs distinct OCaml types. Record the solver revision,
grid, bed, units, clocks, branch point, doses and boundary decisions
with each trial. At the branch point name the next operation, down
to which contact acts next. Save a full tick boundary and replay the
intervening operations in order to reach a cut inside a tick.

* **Release.** Save the tick, next sweep, rim and inventory with
  `h`, `mx`, `my`, `sx`, `sy` in row order. Use little-endian binary64
  blocks so a rounded depth cannot move a bell. Include dye and
  listener state when resuming an experiment.
* **Impulses.** Save ordered additions by tick, contact and cell.
  A film made from a Motion run can replay those additions. It
  cannot infer the original gestures from them.
* **Motion.** Save the motor schedule and each [input](site/freeboard/play.js)
  with its delivery tick, event time, order, contact slot and action.
  Feed each point when it became available. A queued future point
  can change interpolation. Replay the prefix to restore live hand
  and rotor state. The five water fields alone cannot do that.

For each [boundary](#change-the-listener), keep the rule and its
memory separately from its dated settings. When replaying settings,
specify when each takes effect and how long it holds. A changed run
may subdivide a tick differently. Test the settings at the new
accepted dates and compute discharge on the arriving water. When
running the rule live, restore its memory at the cut and let it
decide again. Record any new choices it makes.

### What did the instrument settle?

Follow [Dovetail's recordings](https://github.com/Protonk/Dovetail/blob/f915f209e3144a0ea5b924e7c0bfb554734bf44d/ocaml/RECORDINGS.md).
List the intended histories independently. Save one column of
readings per instrument, even before choosing a question. Give
the observer only the chosen columns. Keep full samples separately
for checking. Declare what counts as equality, for example the same
bell bit or the same time bin. Check for missing jobs and conflicting
retries before comparing distinct histories.

For a finite list, return a checked table from readings to answers
or two histories with the same readings and different answers.
[Ask for another reading](https://github.com/Protonk/Dovetail/blob/f915f209e3144a0ea5b924e7c0bfb554734bf44d/ocaml/PARTIAL.md)
only on unresolved cases. A bigger list can break a successful table.
Try Dovetail's OCaml library for these finite checks. Keep the file
format independent of any particular checkout.

**Can two bells tell time?** On the [tick 72 releases](#try-tick-72)
classify the first ring at 1.620 m as early (by 0.85 s), late
(after 0.85 s through 1.50 s) or absent. Initially reveal only whether it rang
at all. The 120 and 240 Hz trials agree on that bit. Give those
two trials a second bell at 1.630 m, chosen after seeing the peaks.

| Release | 1.620 m | 1.630 m | First 1.620 m crossing, kept for checking |
| --- | --- | --- | --- |
| 120 Hz | Yes | Yes | 0.841667 s |
| 240 Hz | Yes | No | 0.854167 s |
| 480 and 960 Hz | No | Unneeded | None through 1.50 s |
| Same 120 Hz water launched two ticks later | Yes | Yes | 0.858333 s |

On the original four runs the pair settles the question. Add the
last run by launching the identical saved fields at tick 74 with
the same next sweep and the same absolute deadline. The water takes
no steps during the delay. Both bells still ring, yet the
answer changes. Even the sealed maxima agree. No collection of fixed
heights reporting only whether they were ever exceeded can tell this
pair apart. A 1.620 m bell that stops listening at 0.85 s can.

In a local check at `0188591`, Dovetail's two OCaml solvers and checker
agreed on the table and the conflict. The five fields made a round trip
through OCaml unchanged in all 737,280 bytes. On each of the five runs,
OCaml read the sealed samples. Its first crossing step and all tied
faces matched a separate open JavaScript replay at 1.460, 1.620 and
1.630 m and at the exact peak, including silence at equality. This
checks the exchange and a fixed listener. The OCaml interface for
live rules and the cost of long runs still need testing.

## Further experiments with the periodic equations

Keep these as candidates alongside the three tanks. Give each a model
label and its own state. The two-layer pool cannot supply a periodic
three-dimensional velocity. The paper gives us exact controls for
what the displays can reveal or miss. The dye tests below are proposals
derived from the equations. The Lean results concern the velocities.

### Can a smooth flow fool the alarm?

Give the player a stripe and a dial for the amplitude $A>0$ of a
[decaying shear](examples/README.md#holding-a-shear-still). Switch off
at time zero. In the periodic box, with zero dye diffusivity, use

$$
u=(0,A e^{-t}\cos x,0),\qquad
c=\bar c+\varepsilon\cos\big(y-A(1-e^{-t})\cos x\big),
\qquad \bar c\ge\varepsilon>0 .
$$

The shear coasts forever. Its energy falls while the largest dye
gradient grows as $\varepsilon\sqrt{1+A^2(1-e^{-t})^2}$. At any positive date
the player can beat an arbitrarily high gradient threshold by choosing
$A$ large enough. The exact dye variance stays constant. Plot the
computed gradient and lost variance against these answers as the folds
get too fine for the grid. What would our alarm say about this film?

### Can the dye miss a change in the flow?

Start with the [two global coasts](APulso/SquareExample.lean)
called `preparation d` and `preparation (-d)`. Every Fourier coefficient
has the same length at release in both runs. Four contributions
to the [same ratio](paper/A-PULSO.md#13410-keep-even-the-participating-coefficients)
agree, yet the log of that ratio starts changing at rates $d$ and $-d$.
Try $d=1$. Cover the signs and ask which film is which.

Both velocities have the form $(U(y,t),0,w(x,y,t))$ with the same
$U$. The vertical velocities differ initially by $2d\cos(5x-3y)$.
Give both runs the same passive dye with constant $\kappa\ge0$,

$$
c_t + U c_x + w c_z = \kappa\Delta c .
$$

A drop uniform in $z$ gives identical dye films. Even for an arbitrary
matching drop, **the full column averages agree for all time**.
Integrate in $z$ over a period. The vertical terms vanish, leaving
the same planar equation with the same data.

Now prepare $c_0=\bar c+\varepsilon\cos z$ with $\bar c\ge\varepsilon>0$.
Reveal a slice at $z=\pi/2$. At $x=y=\pi$ the four common cosines in
$w$ cancel and $\Delta c_0=0$. The initial dye slopes divided by
$\varepsilon$ are exactly $d$ and $-d$. Let the player recover the
hidden sign by changing the dose and the view. Check an entire film
against $\bar c+\varepsilon e^{-\kappa t}\cos y$ as a separate control.

### Did the same rows receive together?

In the [moving annulus](docs/annulus.md) the ring is in frequency
space. Follow one Fourier row as the band sweeps past, then follow
the band in coordinates $\rho p$ with $\rho=\sqrt{T-t}$. Total energy
falls to zero. Every fixed row eventually goes quiet. A display cut
off at radius $K$ goes blank for $\rho<a/K$, where $a$ is the inner
radius in scaled coordinates. Let the player enlarge the window.

Keep both signs of every frequency. Show the work needed to follow
the prescribed movie alongside the work the velocity actually supplies.
For the original real coefficients the projected products do zero
work in every row. The prescribed work sums to zero while its parts
do not. With the [example bump](examples/annulus.py) and the earlier
date at $\rho=0.1$, the scaled sum of the four-sign readings
$\rho\sum_p m_p/\theta$ approaches $0.115077$.

Pin a late date $t$. Freeze the rows contributing to that sum and
their weights $m_p$ at $t$. Each has gained energy and received net
work since the earlier date, yet is now losing energy and giving work.
Scrub back to a single date $s$. What fraction of the frozen weight
belongs to rows with **both** $w_p(s)>0$ and $e'_p(s)>0$? Keep the
same signed keys as the band moves. Shifting the selection with the
ring would answer a different question.

For example, try $\rho(s)=1.5\rho(t)$, chosen after trying several
spacings. These local calculations use the prescribed work.

| $\rho(t)$ | 0.0200 | 0.0125 | 0.0100 | 0.0075 |
| --- | ---: | ---: | ---: | ---: |
| Share receiving and gaining together | 55.76% | 55.80% | 56.04% | 55.93% |

At $\rho(t)=0.02$ the share falls to 29.68% with a factor of 1.25
and 26.45% with a factor of 2. Can the same rows sustain both signs
through an interval? Try the [three-date question](docs/three-dates.md)
next on an actual periodic flow. Keep this measure of overlap between
Fourier rows separate from the accounting of dye mass.

### Can we keep two empty rows empty?

Can we fix the movie by changing phases and directions? Pause when
the outer radius in lattice units is $\sqrt{8^2+1.5}$. Pick the rows
$q=(8,0,0)$, $p=(8,1,0)$ and $s=(8,0,1)$. The movie asks for zero
input at $q+p$ and $q+s$. Inspect products out to twice the occupied
radius so these empty outputs stay visible. At first coordinate 8
only $y^2+z^2\le1$ fits. Each output has exactly one pair of inputs
in two orders.

Point the velocities at $p,s$ along $z,y$ respectively. Turn the unit
direction at $q$ to $(0,A,B_0)$. After factoring out the two input
amplitudes, the projected outputs have magnitudes $|A|$ and $|B_0|$.
Silence one and the other is loudest. Now let the player turn **all
three** and try again.

**One dye pattern can test both outputs.** Split from this snapshot.
Follow the prescription in one film and release the velocity into the
unforced equation in the other. Use the same passive transport law
$c_t+u\cdot\nabla c=\kappa\Delta c$ in both. Start with
$c_0=(2+\cos(2y)+\cos(2z))/4$. The initial dye and its first time
derivative agree. Four Fourier readings of its second derivative
cannot all agree, even with complex directions and conjugate partners.

<details>
<summary>How small can the largest disagreement be?</summary>

Replace 8 by any integer $d\ge2$ with outer radius $\sqrt{d^2+1.5}$
inside the movie's time range. Write $b$ for the prescribed input and
$B$ for the projected quadratic input as in the
[annulus calculation](docs/annulus.md#where-the-equation-is-missing).
The difference in $c_{tt}$ at release, coast minus movie, is
$-(B-b)\cdot\nabla c_0$. The common viscous and dye diffusion terms
cancel. For $k=q+p,q+s$ and $\ell=e_y,e_z$, read the coefficient
at $k+2\ell$. It is $-i\ell\cdot B_k/4$. The other three shifts
would require first coordinate $2d$ and transverse length greater
than 2, beyond the sum of any two occupied rows there.

Multiply these magnitudes by four and divide symbolically by
$x_q x_p=x_q x_s$. Write $R=4d^2+1$, $\gamma=1+d^{-2}$.
With unit directions $(0,A,B_0)$ at $q$ and $(-C/d,C,D)$ at $p$,
the two orders give $(-AC/d,0,AD-B_0 C)$ before projection up to
a common phase. Project perpendicular to $(2d,1,0)$. The two
readings are $|2AC/R|$ and $|AD-B_0 C|$. Swap $y,z$ for $q+s$.

Let $r$ be the largest of the four. Exchange axes if needed so
$|A|\ge|B_0|$. Then $|C|\le Rr/(2|A|)$ and
$|D|\le(1+R/2)r/|A|$. Since $\gamma |C|^2+|D|^2=1$ and
$|A|^2\ge1/2$,

$$
r\ \ge\ \sqrt{\frac{2}{\gamma R^2+(R+2)^2}} .
$$

Equality is possible. Take $A=B_0=1/\sqrt2$,
$D=(1+2/R)C$, choose $C>0$ to normalize and swap $y,z$ for the
direction at $s$. At $d=8$ the best possible score is about $0.003861$.

</details>

Show the scale beside the score. In this example $x_q x_p/\theta$
is only about $1.72\times10^{-33}$ at $d=8$. Evaluate the formula
before multiplying tiny numbers. A blank image could hide the entire
disagreement. This checks exact support at one instant. It gives no
uniform lower bound as the band moves out. For an actual solution the
[joining test](paper/A-PULSO.md#14217-how-much-of-the-hand-must-stay-together)
asks whether $\rho\sum_p m_p$ tends to zero with a fixed earlier
date. A finite set of samples cannot settle that limit.

### Can one early release settle arrival?

Hold the [unit cosine shear](examples/README.md#holding-a-shear-still)
still with its own force until $H=1$. Drag the switch to $s$ and
let a copy coast for $h=1-s$. Compare the finite discount
$D_s=\exp(-(1-e^{-2h})/2)$ with $(eh/2)^4$ as in
[the arrival test](paper/A-PULSO.md#1215-one-release-can-settle-arrival).

| Switch | Discount | Threshold | What this switch tells us |
| ---: | ---: | ---: | --- |
| 0.30 | 0.68612 | 0.81931 | Undecided |
| 0.35 | 0.69508 | 0.60913 | The forced motion reaches 1 |

The [test](APulso/EarlyRelease.lean) needs strict excess at one
attained date. Keep the fresh global reading $G=e^{-1/2}$ alongside.
It lies below both thresholds. The [stationary solution](examples/RestoreShear.lean)
independently settles arrival here, and this shear can coast forever.
In general, reaching the forced horizon leaves the global future open.

## What to build first

1. **Excursion.** [Tick 72, the two bells and the first sends](waterworks/excursion.ml)
   run from a saved preparation. [Contrast](waterworks/contrast.ml)
   checks the curtain, predicts the first spill's dye mass and
   replays the gate. Try the [two strokes](#two-strokes-at-the-ordinary-rim)
   on finer grids, keeping the same physical cup and disks.
2. **Impulse.** [Play the tick 84 edit](https://protonk.github.io/a-pulso/waterworks/)
   and try [all four corners](#two-histories-two-futures-one-push).
   Check the early reversal. After a restore, check the water, dye
   and tips against playback from the start. Try an edit with no
   matching live preparation and stop before its next disputed push.
3. **Motion.** Run the outlet comparison and the reserve intervention
   from OCaml. Verify that a later delivery leaves the earlier prefix
   unchanged. Pass the resulting impulses to the film and the released
   water to the boundary experiments.

For every branch, check accepted step lengths, field values and exits
against a direct run with the same inputs. Measure time and memory on
the quiet and hard trials. Keep long runs off the animation loop and
verify that returning to a parked game leaves ordinary play unchanged.
