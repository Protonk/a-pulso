# Waterworks

[Freeboard](https://protonk.github.io/a-pulso/freeboard/) begins with a
gesture a player can feel. Waterworks begins with an experiment someone
else can repeat. Give them the water at a particular instant. What else
must they keep to answer the question?

Three tanks share Freeboard's two-layer model. [Run Excursion](waterworks/)
to save a release, search by ear and test the crossing against a real
outlet. [Follow a drop](waterworks/README.md#follow-a-drop) through
the two layers to the rim. [Open Impulse](https://protonk.github.io/a-pulso/waterworks/)
to remove a push from the film. [Motion](waterworks/CONTEST.md)
can now drive different pools with the same commands from code.
The [experiment notebook](FREEBOARD-PLAN.md)
records preparations, measurements and proposed calculations.

| Tank | What does the experimenter keep? | Where to work |
| --- | --- | --- |
| [Excursion](FREEBOARD-PLAN.md#excursions) | The water at release | Choose a rim, listen for a crossing and trace a spill from OCaml. |
| [Impulse](FREEBOARD-PLAN.md#history) | A film's dated pushes | Scrub, remove a push and compare runs in the [browser player](site/waterworks/). |
| [Motion](FREEBOARD-PLAN.md#rules) | A gesture and motor commands | Change a rule in OCaml and find the first contact that responds differently. |

At every cut ask **what can still respond to the water?** Try the
same question about the hand, the hoop and a gate that can see dye.

Try [two tests of what a square should remember](waterworks/README.md#which-differences-survive-a-wait),
one across the water and one through its depth. Then [compare pools](#how-should-we-compare-pools)
on the same questions as we resolve more of the motion.

## One instant, three futures

Freeze the [moving hand and hoop](FREEBOARD-PLAN.md#what-if-we-repeat-the-motion)
at the start of tick 85, before either contact acts. The clock runs
at 120 ticks per second.
**If we take both away now, will more water spill by 1.50 s or less?**
Let a person predict, then run both futures from the unedited film.
Letting go spills 9.471 L. Continuing the gesture spills 2.811 L.

Now go back to tick 84 at 0.70 s. Keep the hoop's push and remove
the hand's. In a separate Motion trial skip that piece of the gesture
and rejoin the path on schedule. At the start of tick 85 the two edited
runs agree in all five water fields and in the 89.22 mL already out.

Cover the answers. **With the push gone, will the total exceed
3.25 litres?** Read across a row to find the effect of the edit.
Read down a column to find the effect of changing what happens next.

| What happens from tick 85 | Kept | Removed | Removed minus kept |
| --- | ---: | ---: | ---: |
| Excursion · detach both contacts | 9.471 L | 10.910 L | +1.439 L |
| Impulse · play the original remaining pushes | 2.811 L | 3.477 L | +0.666 L |
| Motion · run the gesture and motor commands | 2.811 L | 3.105 L | +0.295 L |

These are [local checks](FREEBOARD-PLAN.md#how-long-does-the-match-last)
at `c6e7f7b` on the ordinary grid. We measured cumulative volumes at
1.50 s and rounded after subtraction. Of the 10.910 L in the edited
release, 10.821 L left after the cut. All six totals held through 5 s
in this trial. At 0.75 s the edit already increases loss on release,
but still saves water in the other two rows.

**Try to break the match.** Omit two hand pushes, ticks 84 and 85,
then rejoin the path. At 85 the motor still prescribes the same speed.
The recorded hoop push was a response to the original water. The live
hoop responds to the edited water. Their pushes differ before the hand
returns. By tick 86 the largest depth difference is already 0.0763 mm.
Releasing both at this point would start from different water. Run
them on instead. At 1.50 s the film edit spills 4.270 L and the live
skip spills 3.535 L.

## What happens when I press Remove?

The [historygram](site/waterworks/history.js) below the film has one
bar per push. Scrub to a bar to light the cells that hand or hoop
touched. Remove the hand push at tick 84. The strip outlines the
missing bar and the film **stops before the next choice**. Here the
hoop moves first at tick 85.

> The hand's push is gone. The hoop is about to push.
>
> Water out so far · **Kept** 90.616 mL · **Removed** 89.222 mL
>
> **Repeat the old pushes** · **Let them respond** · **Take both out**

[Compare the two hoop loads](FREEBOARD-PLAN.md#the-instant-after-remove).
The first comes from the original run. The second comes from a run
that skipped that piece of the gesture. The [worker](site/waterworks/projector.js)
offers **Let them respond** only when the two prepared runs reproduce
their respective columns up to the choice. Try removing just the hand
push at tick 86 instead. We have no responding pair for that edit.

At tick 84 try **Whole second stroke** too. It spans 30 hand
pushes. Waiting for the end silently chooses 29 intervening hoop
pushes. At 0.95 s the two edited pools differ by only 4.06 mL in
total spill, yet by as much as 20.3 mm in local depth. Choose at tick
85 how the hoop should act during the gap. At tick 114 decide whether
to take both contacts out, from the water each choice actually made.

Keep the original film. Pair **Kept** and **Removed** under the same
choice. Plot **Removed minus Kept** over time. Keep the continuation
and deadline beside the result. Let the visitor try the other
continuations against the same prediction. For a harder test
give [two histories and two futures](FREEBOARD-PLAN.md#two-histories-two-futures-one-push)
equal space. See if a prediction survives all four combinations.

### How to test the design

Our first draft had only the three edited totals. Opus 5.6 asked
for the kept runs and predicted where a longer omission would break
the match. We ran both tests and brought back the screen after
**Remove**. Opus spotted a risk in waiting until the end of the
stroke. A visitor could think the experiment was over and mistake
the remaining choices for playback controls.

Try the earlier choice with a new visitor. Let them make one edit.
Ask how much water the push kept in.
Listen for them to ask what the hoop did next and how long we waited.
Try the same test with a whole stroke. Keep the choice explicit even
when a responding run is available. We want to learn which experiment
the person meant to ask for.

## Which water gets out first?

Start with [tick 72](FREEBOARD-PLAN.md#try-tick-72). Lift the hand
and hoop at 0.60 s. Seal the pool and run to 1.50 s at 120 Hz.
Give the search only a bell. It rings if any wall cell exceeds
the chosen height at an accepted outlet test. Check 1.460 and
1.650 m, then bisect until the gap is under one millimetre.
A run cut short without a ring settles neither end. Eight midpoint
answers put the hidden peak of 1.635221 m in (1.63515625, 1.6358984375] m.
Now vary where and when the bell listens. [Make the rim respond](FREEBOARD-PLAN.md#change-the-listener)
to a crossing. Before bisecting again, check that lowering the
setting always preserves a yes.

Open the ordinary 1.460 m rim from the same release. Check the
first spill against the sealed crossing. At 0.650 s the right wall
sends 0.807149 mL through lanes 64–66 together. **Did any come
from where the hand stopped?**

Trace those three sends [back to release](FREEBOARD-PLAN.md#which-water-supplied-this-spill).
Predict the recovered dye, then replay twice. Each time put 1 mg
in a disk of radius 1 cm centred on an upper cell. Try the last hand
cell (182, 86), then the wall cell (191, 65), counting from zero.
The [checked experiment](waterworks/contrast.ml) gives zero, then 0.234655 micrograms.
The six ticks contain eight accepted pairs of sweeps. Water can
cross at most eight columns. The hand cell is nine away.

Weight the source fractions by the original layer volumes. Their sum
must give the spill. Forward and backward checks use the same transfers,
so agreement tests the accounting. Use the [exact translation and mixing
checks](FREEBOARD-PLAN.md#what-would-persuade-us) to measure numerical
spreading. The [grid comparison](FREEBOARD-PLAN.md#does-the-same-drop-reach-the-cup)
leaves the amount recovered unresolved. Even at a common release
rate, a finer grid can send more water and less dye.

### Who filled the cup and which push mattered?

Give [two adjacent rows](FREEBOARD-PLAN.md#which-water-went-over)
one prescribed push each. Removing a push leaves the row's water in
place. Ask for two predictions before revealing either answer.
Where would you put dye to recover the most in a cup at the far wall?
Which push would you remove to save the most water?

The second row supplies no water to that cup. Removing its push
saves all 30.688 mL. Removing the first row's push spills another
111.39 mL. Now predict what removing both does. The cup stays dry.
Shares of a fixed spill must add up. Here the effects of the edits
do not. Try [two ordinary strokes](FREEBOARD-PLAN.md#two-strokes-at-the-ordinary-rim)
on separate paths. At 120 Hz both are needed to fill the cup.
Mark the water at the start of the first stroke and none of that
mark arrives in time.

### Can a drop release clear water?

Give [every tank a bottle](FREEBOARD-PLAN.md#a-bottle-of-contrast-dye).
Specify time, position, footprint, layer and mass. With fixed gate
settings, check that adding dye changes no water field, contact,
step or exit. A drop becomes an intervention if a rule can read it
and act on the reading.

In a pool at rest, let dye at lane 85 open the rim on the next tick.
Catch water five lanes away. The open setting sends 30.760 mL
into the cup, with zero trigger dye. Check the source with a second
colour by replaying the recorded openings. At 1 mg/L in the upper
water at the cup, the experiment recovers 0.030760 mg.

Now remove the trigger dose. Stop at the first gate decision.
A recording still opens the rim. A gate looking for this colour
stays shut. Recompute source fractions if the transfers change.

## Can we see the water fold?

Try [a line beside a small disk](waterworks/DEFORMATION.md) in the
tick 84 gesture. Keep the hoop and a vertical section sees three
crossings of the sampled line. Detach the hoop and it sees one.
The count survives a finer grid. The length changes. Follow the
disk at the surface, at the upper-half velocity and by the dye
actually transferred. Keep the motion of samples separate from
the mass in the two layers.

Keep explicit dye diffusivity and unresolved vertical stirring out
of these trials. Use the ordinary donor for source weights. Compare
a limited reconstruction on the same water when asking about shape.
It resolves a clear gap better but [loses additivity](waterworks/DEFORMATION.md#can-we-still-ask-which-water-filled-the-cup).

Use the bottle to test Motion too. A prescribed strain exposes a
false vertical transfer when the two sweeps restore equal halves
separately. [Combining all four faces](waterworks/DEFORMATION.md#can-rotating-the-water-change-layers)
removes it. A second angle effect in freely evolving water points
to the transverse momentum flux. The [mirror trials](waterworks/TURN.md)
separate the wall reaction from internal transfers. Sharing a corner
stress cancels the fitted correction's contribution to the moment
of the cell averages. Enforcing that cancellation on the entire
transport can lose a real signal.

## What should a square remember?

In the [four-cell riddle](waterworks/RIDDLE.md) the same first
moments and cell stresses hide opposite transfers through a cut.
The [proof](examples/Water/Unseen.lean) and [experiment](waterworks/mirror.ml)
give a check at release. Opus 5.6 suggested following each parcel
to the first face it reaches. Record the mass and sideways momentum
due through each face by each date. Straight paths give the initial
rates. Once the surface tilts, pressure can turn the water before it
arrives. Use that record to check a calculation at release.

On a second visit Opus proposed [the stripe experiment](waterworks/STRIPES.md).
Start with eight periodic rows. We know the whole motion by translation.
Carry a slope or rebuild it from nearby averages. Try both with the
same flux and clock, then change the flux. Read finer runs over the
original eight rows. In the nine-strip test even dividing each row
in three leaves P and Q identical in every velocity average. Check
what survives initialization. Give the observer only the readings
at 2.50 and 7.50 s. Try to predict the reading at $10/9$ s.

Opus offered three parcel totals that answer all three questions.
We added R. It has the same three totals as P. At $5/3$ s even the
**sign** differs. Keep some times, positions and preparations out
of the choice of what to remember. A recording for a particular
question can be cheaper than water that can take another push.

The [balance proof](examples/Water/Stripes.lean) and the
[OCaml counts and numerical trials](waterworks/stripes.ml) use
[shared arithmetic](examples/Water/README.md#reuse-the-formulas).
Compare the ordinary JavaScript fluxes on the same rows. Keep the
periodic boundary in the experiment. The player has walls.

### Would the hoop feel the difference?

First isolate one column at the resting depth of 1.12 m. Leave out
horizontal transport. In the [strip's depth coordinate](site/freeboard/strip.js)
$0\le z\le\pi/2$, give it the horizontal velocity

$$
u(z)=0.05(7\cos(7z)+9\cos(9z))\ \mathrm{m/s}.
$$

Every quarter has zero average. At quarter boundaries the two sines
in the integral cancel. Use the strip's ordinary damping for 0.25 s.
The ninth mode decays faster than the seventh. Read the velocity
the [hoop](site/freeboard/hoop.js) would sample, without pushing.
It weights the top and bottom halves by $1+b$ and $1-b$, with
$b=\sqrt{2}-1$. With $T=0.09\times0.25$ the exact reading for this
column is $0.1(1+b^2)(e^{-81T}-e^{-49T})/\pi$ m/s.

| Velocity seen by the hoop | After 30 waits of 1/120 s |
| --- | ---: |
| Keep two or four layers | 0 m/s |
| Keep eight or sixteen layers | −0.006355 m/s |
| Evolve eight layers and refit from the two half averages after each wait | −0.000834 m/s |

The [column experiment](waterworks/DEPTH.md) repeats the calculation
with the current reversed. Keep the contact weights fixed
for both sensing and pushing. As a separate experiment give the
contact a smooth weight $(\pi/2)\cos z$. Its two half averages
agree with the hoop weights. It reads zero throughout the exact
motion because the first cosine is absent. Changing what the hoop
can feel is a separate choice from resolving more of the water.
If the hoop pushes too, compute its work with the same weights
used to apply the impulse.

### How should we compare pools?

The [sealed comparison pool](waterworks/BASIN.md) extends the
[many-layer strip](examples/freeboard/stress.md#keep-more-of-the-initial-current)
to both horizontal directions in OCaml. Combine [all four faces](waterworks/joint.js)
under hydrostatic pressure, then restore equal layers by overlap,
carrying each donor's momentum and dye. Measure the wall forces
separately. The [checks](waterworks/basin_reference_test.ml) match two
slabs to `JointSlabs` and a flow constant across the width to the
strip. The [proof](examples/Water/Basin.lean) bounds how much each
slab can send and sums the shares after remapping. The model still
assumes hydrostatic pressure. It cannot test that assumption.

Try the column's hidden current in a circulation. After a quarter
second on a 48 × 24 grid at 120 Hz, eight slabs put 6.386 µg of a
1 mg dose east of the line. Refit the velocities from their two
half averages after the first step and just 0.417 µg gets there.
Leaving the dye rule alone makes this a test of the water.

Run today's pool alongside the new one with two, four and eight layers.
Give each run the same detailed preparation. A five-field snapshot
cannot recover a missing depth profile. For a developed wave, replay
the preparation from the earlier common start.

1. **Compare the same water.** Sum fine volumes, momenta and dye
   masses over the original footprints and half depths before
   forming velocities or concentrations. Sum actual transfers across
   each physical cut over the same time window. Keep the two
   directions separate. Record accepted steps and the time reached.
   Save each question with its preparation, rule, measurement and
   deadline so that the next model can answer the same question.
2. **Find the first loss.** Check the initial averages, advance one
   common interval and compare again. Then let each solver run freely.
   On the fine grid refit the velocity profile once from the two half
   averages. Repeat with a refit after every step. Measure the energy
   change at each refit separately from the work of contact.
3. **Vary one thing at a time.** Change the horizontal grid, water
   clock and number of layers independently. Keep both the prescribed
   strain and the released [rotation test](waterworks/DEFORMATION.md#can-rotating-the-water-change-layers).
   Only the prescribed flow has a known zero lower dose. Follow the
   wall reaction, the fold and the dose recovered at the rim.

Return to the hoop. First integrate one prescribed push over each
grid's cells and layers. Then repeat the same gesture and motor
commands at [120 Hz](waterworks/contact_clock.js), letting each
contact feel its own water. Compare hoop load and work on the
water. Open the same rim and measure the first exit and cumulative
spill at the same dates. Trace each dye dose on that run's transfers.

**Try a contact before a whole gesture.** In a sealed pool one
metre deep put opposite currents in the two halves. Relative to
the centre, give the upper half velocity $(-y,x)/4$ in m/s,
reversed below. At cell centres multiply by one out to radius 2 m,
then by $\cos^2(\pi(r-2)/0.8)$ out to 2.4 m, then by zero. Run
uncoupled with ordinary damping for 0.25 s. Give the default hoop
one free contact from rest, lasting 1/120 s. Read its angular speed.

| Grid | Ordinary (rad/s) | Four faces with fitted stress (rad/s) |
| --- | ---: | ---: |
| 192 × 96 | 0.0099398 | 0.0100735 |
| 576 × 288 | 0.0101215 | 0.0101254 |
| 960 × 480 | 0.0101586 | 0.0101285 |

At `a645de0` all six trials took 360 accepted steps at 1440 Hz.
Even with the same water clock, which rule spins the hoop faster
depends on the grid.

The [matched trial](waterworks/BASIN.md#start-with-a-current-every-grid-sees)
uses 60 accepted steps at 240 Hz on 192 × 96 cells. It reverses
the current and checks both work readings. The motor can supply
work while the water loses energy. The free hoop gives a reason
to replay the preparation. Ordinary Freeboard reads 0.009946 rad/s.
With eight slabs the same half averages give 0.009754 rad/s when
each half starts uniform and 0.009968 rad/s when the first and
third cosines supply the initial profile. The difference survives
sixteen slabs on this grid.

**Can the first measurement mislead us?** [Two matched pushes](waterworks/ORDERING.md)
leave different currents behind the same first contact. Cancelling
the first discrete mass imbalance still leaves a delayed hoop gap.
At a particular [donor crossing](waterworks/LABELS.md), compare
every positive piece with an integer calculation. Follow two labels
through a prescribed second deformation. One direction of stretch
can hide the entire effect of forgetting order.

**Now start from rest.** In the [live contest](waterworks/CONTEST.md)
keep the hand and hoop at 120 Hz. Try 480 and 960 Hz water. At
eight slabs, repeatedly restoring the first and third cosines
increases spill at both clocks. The fit itself adds kinetic energy.
To isolate order, [exchange two velocities](waterworks/CONTEST.md#change-the-order-without-paying-for-a-fit)
in each half once. The contact inputs agree exactly. By 1.50 s
the exchange reduces dye below the midpoint by about 2.22 µg
on both clocks. The change in first faces disappears on refinement.

**When should Freeboard change?** Leave a difference open if
refinement moves it as much as changing the rule. A finer calculation
still depends on the chosen equations. Take the cheapest improvement
that survives new gestures and readings back to a playable trial.
Check depth, volume, signed work and sustained frame cost. Let a
player try the change beside the original. Keep the ordinary pool,
browser film and bottle unchanged during this investigation.

## What can an observer find out?

Use [Dovetail's finite checks](FREEBOARD-PLAN.md#what-did-the-instrument-settle).
List the possible trials and what the observer may read. A new reading
can use the same run. A changed intervention takes a fresh run. For
each question, give a checked answer for every listed case or exhibit
two with the same readings and different answers.

Try to identify three hidden gates from an opening bell. One always
replays **open**. Two read the same upper cell at rest and open at
0.5 and 1 mg/L respectively. Before the first test, give the clear
cell two doses, each raising its concentration by 0.6 mg/L. All
three gates open. Even the complete water and dye records agree.
Which trials should we ask for next?

Withhold one dose. Only the 1 mg/L gate stays shut. Withhold both.
Only the recording opens. These trials identify the three candidates.
Add a gate set at 0.1 mg/L. It agrees with the 0.5 gate on every
trial so far. Try a single dose giving 0.25 mg/L.

## What travels with the water?

Use [native OCaml](FREEBOARD-PLAN.md#one-model-three-tanks) for
Excursion and Motion. Both must work without graphics. Keep the
Impulse film in browser JavaScript so it can run on its own. Have
OCaml send batches to a local Deno process running that same solver.
Send live gate rules up front so they can act before discharge.

Save the [exact point in the update](FREEBOARD-PLAN.md#what-crosses-between-tanks)
as well as the clock time. The hoop can already have acted at 0.70 s
while the hand still has to push. Keep the revision, grid, bed, clocks, sweep
order, fields, tracer and inventories. Store an earlier reproducible
start for any part of the film we let someone revisit.

For each hand, rotor, gate and experiment program, state what it will
do next. A program that moves the rim after hearing a bell belongs
on this list too.

| Choice | What to save | What happens after an edit |
| --- | --- | --- |
| Detach | When it stops acting | Cancel its pending actions |
| Follow a recording | Source run and ordered, dated actions | Apply the same commands or impulses to the new water, stating which |
| Respond | Rule, memory and the inputs fixed from outside | Read the changed water and compute new actions |

Keep the distinction at every level. In Motion, the hand responds to
the current while the person's path is prescribed. The path says
nothing about how that person would react to seeing a different wave.
For a recorded gate, preserve the opening settings. Compute the actual
discharge from the water that arrives.

Never merge trials simply because their water fields match. If the
live state cannot be restored or reproduced, leave that continuation
unavailable. A new hand with a new reserve is a new intervention.
Record the parent run, edit, continuation and requested horizon.
Record the last time actually reached. If the preparation stopped
short, there is no water at the requested cut to experiment on.
If a continuation stopped short, report what was seen up to that
point and leave its final total unknown.

## What to build first

1. **Excursion.** [Two experiments](waterworks/) reproduce the
   [two bells](FREEBOARD-PLAN.md#what-did-the-instrument-settle),
   [interior curtain](FREEBOARD-PLAN.md#can-you-ring-the-inside-while-the-outside-stays-silent),
   first spill and remote gate. The tests cover the corner, the two
   rows and the two strokes. Keep the tested releases, dates, doses and
   exits as comparisons for a later solver port. For now run the same
   JavaScript water in the browser and the local worker.
2. **Impulse.** The [film](site/waterworks/) plays the tick 84 edit.
   The [recorder tests](waterworks/record_test.js) check the intact
   replay, the match at tick 85 and the order of two hands in one
   tick. The [replay tests](waterworks/impulse_test.js) compare all
   eight runs with and without a backward seek. Try the
   [four corners](FREEBOARD-PLAN.md#two-histories-two-futures-one-push)
   with the bottle. Ask a visitor to find the first change of sign
   before revealing the final totals.
3. **Motion.** The [live trial](waterworks/CONTEST.md) compares two
   withdrawals, two edits and several water rules. Next isolate the
   first changed discharge and the next push. Pass the new impulses
   to the film and the released water
   to Excursion. Reproduce all six opening runs and the whole stroke
   from saved inputs.

Measure the cost of repeated branches. Vary the [contact and water
clocks](FREEBOARD-PLAN.md#which-clock-matters) separately, then the
grid and sweep order. Try [sharpening peaks](FREEBOARD-PLAN.md#does-a-peak-sharpen-after-the-lift)
in the pool. Study the moving annulus and global regularity with the
[periodic equations](FREEBOARD-PLAN.md#further-experiments-with-the-periodic-equations).
A bell in a two-layer simulation cannot settle regularity for a
three-dimensional solution.

## What can we do faster without changing a reading?

Freeze each named solver, preparation and clock separately.
Use 480 Hz for the main [live comparison](waterworks/CONTEST.md)
and 960 Hz for a second clock, always with 120 Hz contacts. Keep
the ordinary player as its own control. Compare the same binary
inputs, decisions, order of arithmetic and outputs. Count the cost
of building and updating an index as well as using it. Report the
water step, contact worker, observers and whole run separately.

The [reference calculations](waterworks/addresses.js) still do
the full searches. [Test them](waterworks/addresses_test.js) with
`deno test waterworks/addresses_test.js`. The [performance folder](waterworks/performance/)
holds the first measurements and reproducible binary fixtures.
Range search wins on the transported lines and loses to a full
scan on the zigzag. Sparse spill queries repay the cost of copying
one capture when asking about all three outlets separately.

The [second performance record](waterworks/performance/records/2026-12-31-m5-second/)
includes both clocks, two implementation languages and a separate
test of their exponentials. Keep the current player and the separate
native damping calls as controls. The [next three experiments](waterworks/performance/README.md#what-to-try-next)
change the write stride, the number of simultaneous outlet questions
and the number of exponential calls in an otherwise identical loop.

The [stretch cube](waterworks/performance/CUBE.md) supplies a
different exact exclusion. After sixteen decisions, every
interaction of orders one through five vanishes. The sixth and
sixteenth both survive. The [spill polynomial](waterworks/performance/SPILL.md)
uses another variable. It terminates after twelve changes of half
at the first spill, even though sixteen are possible on a control.

1. **Fold.** Pin the 191 vertical cuts to their
   integer face numbers. At tick 180 the 513 surface samples in
   [launch order](waterworks/DEFORMATION.md#can-the-hoop-fold-a-line)
   give 17 strict crossings with the hoop and 12 without it. Range
   search still wins on those two lines. Direct placement counts
   the exact intervals, reserves one contiguous range per cut and
   writes the original labels and directions in launch order. Its
   scratch buffers take 2,562 bytes even on the 97,792-event zigzag.
   With just 382 events, spreading them over 191 cuts or placing
   them all on one changes the winner in native OCaml.
   Keep checking exact touches and both floating neighbours against
   the actual cuts. A missing sample invalidates the line.
2. **Walk back from an outlet.** On the separate fixed release
   from tick 72, the first sends on faces 256–258 at 0.65 s
   have nonzero response at 89 upper and 88 lower addresses out
   of 36,864. Owning the signed transfers from capture avoids a
   second copy. Check every scalar bit, including every zero, against
   the full reverse. For a later reading at 0.70 s retain all six
   earlier discharges. Omitting them changes 974 weights. Track
   even orders in the upper half and odd orders in the lower.
   Order 36 survives at 0.775 s. A final zero alone gives no
   permission to skip intermediate work. A changed gate or path
   needs a fresh history.
3. **Water step.** The two velocity components of
   one column use the same odd mode indices and local damping time.
   Sharing one exponential per mode at that address preserved every
   slab and accepted duration on both live clocks. The [real proof](examples/Water/Damping.lean)
   distinguishes different local clocks even when eight rounded
   factors coincide. Keep the operation order and every term in
   each sum.
   The worn tile at (17, 1) damps 10% faster than its reflected
   partner. The [hairline](site/freeboard/shaders.js) changes only
   the picture. A symmetry of the rectangle cannot license copying
   a solution.

Allow integer identities and geometric bounds on **where** to look.
Do not summarize, average, quantize, snap, prune by tolerance or
assign one reading to a region of the flow to gain speed. The
existing solver's own measurements and the deliberately destructive
refit remain fixed experimental inputs.

Before timing a changed water step, [replay](waterworks/CONTEST.md#hold-the-contact-dates)
the first overtopping step from identical water and pending clock
state. Compare accepted
duration, pre-discharge heads, all sends, ordered donor pieces and
the next contact. Keep the [integer ruler](waterworks/LABELS.md)
beside that test. Matching a floating-point mistake reproduces a
particular implementation. Correcting that mistake changes the
experiment and deserves its own comparison.
