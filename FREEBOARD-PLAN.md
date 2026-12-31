# Waterworks

Waterworks will be a separate interface for three Freeboard pools.
Bring the same moment of play into each, pause it, change one thing
and step forward. Keep [ordinary Freeboard](https://protonk.github.io/a-pulso/freeboard/)
as the control. The pool readings below come from local experiments.
The interface and the [bottle of contrast dye](#a-bottle-of-contrast-dye)
are proposals.

| Pool | What can I change? | What do we keep? |
| --- | --- | --- |
| [Excursions](#excursions) | Lift my hands here. How high will the water go? | The water at release, with every contact detached |
| [History](#history) | Take one push out of the film. What happens next? | The other recorded impulses in the chosen history and future |
| [Rules](#rules) | Change how the hand meets the water. What does the same gesture do? | The path, contact dates and motor commands |

The [paper](PAPER-PLAN.md#the-question-that-holds-the-paper-together)
asks what becomes of a state when we turn the force off. First check
that the forced run reached the requested tick. If it stopped short,
show where it stopped. There is no state at the requested date from
which to start the experiment.

Park the player with everything needed to resume. Save the recording,
solver revision, grid, clocks, contacts and branch point. Line up the
views by simulated time. Keep one camera, one scale and the last date
actually reached by each run. Let a player carry a branch into another
pool and see which inputs will travel with it.

Try one question across all three. **Did the water under my hand go
over the rim, or did the wave send other water out ahead of it?**
Select a spill, [find its sources](#which-water-supplied-this-spill)
and test the answer with dye. For experiments on global regularity
and the moving annulus, see the [periodic equations](#further-experiments-with-the-periodic-equations).

## Excursions

**What is the highest rim over which this water will spill if we leave it alone?**

### Start from a tick in ordinary play

Use the [workshop](site/freeboard/workshop.js) to copy the water into
the [ordinary solver](site/freeboard/fluid.js). Keep the depth and
all four momentum fields in every cell, the bed, the clock and which
way the next sweep goes. Lift both hands, cancel pending strokes and
detach the hoop. A hoop left to turn freely would still push the water.
Keep pressure, transport, mixing and the walls.

Save several dates in a single stroke. At each date ask what would
happen over the next second if we let go. Can a player raise the
surface under a hand while lowering the greatest height the wave
will reach at the wall?

### Choose the rim after seeing the wave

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

### Try tick 72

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

Drop dye under the departing hand. Compare the first spill, the
date of the sealed peak and the dye mass recovered by face and date
in the open run.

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

Record the actual additions to `mx`, `my`, `sx` and `sy` by cell,
date, contact and order. Start with the same grid. Use the
[hand experiment](site/freeboard/exterior.js) as a precedent.
Disconnect the live contacts. Apply the recorded additions once
at each original date and recompute their work on the receiving
currents.

Test impulse replay in the moving trial from rest. At the start
of each 120 Hz tick, apply the hoop's additions first, then the
hand's. A subdivision adds no new impulse. Check all five water fields and cumulative
spill at every tick. In a local replay at f21c336 these matched
exactly. Omitting just the hand's additions at tick 84 (0.70 s)
and keeping every later addition changed the volume at 1.50 s
from 2.811 to 3.477 L. The recorded hoop impulses act as external
inputs on the edited branch. A live free rotor could respond differently.

### The time traveller

Open History with a short film of the moving trial. Put a
**historygram** immediately beneath the film. Let anyone scrub,
remove a push and play forward without the console.

Give each hand and the hoop a row. One bar is one push, the whole
bundle of impulses that contact delivered in one physics tick.
Time runs left to right. For the height of the bar, sum the lengths
of the horizontal momentum increments over the cells and multiply
by cell area. Use one scale for the whole film.
Leave quiet intervals blank. Keep the ordered additions to both
layers behind the bars. Their magnitudes alone cannot replay a push.

Drag the playhead back to 0.70 s. Tap the hand’s bar or use the
arrow keys to move between ticks and rows. Pause just before the
push. Light up the cells it touched at tick 84. Can you make more
water spill by taking that push away?

Press **Remove**, then **Play**. Keep the original film and outline
the missing bar on the edited run. Recompute from the last saved
state before the edit, applying every later impulse in its original
place and order. Label the recorded hand and hoop as the sources of
those impulses. Draw each run's white strokes from its own transported
tips. **Restore** puts the push back. Allow one removal at a time.

Keep the camera, playhead and scale fixed when switching runs.
Step one physics tick at a time even if the display skipped a frame.
On a phone, expand a cluster of bars to pick a single tick. Test
that scrubbing in either direction finds the same water as playing
from the start. Stop at the last computed state if a run fails.

### Two histories, two futures, one push

Borrow [Knell’s fourth corner](https://protonk.github.io/knell/paper/square/)
and its [paired controls](https://github.com/Protonk/knell/blob/1e325f324f05231b490c1f8a292dc36099031957/site/paper/square/index.html).
Put four equal choices beside one large film. Stack them above it on
a narrow screen. Within **each** corner switch between **Kept** and
**Removed**. That gives eight runs with one question about the same
push. Cover one answer, invite a prediction and let the player reveal it.
Show both volumes at the playhead and the difference in millilitres.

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

Give the bottle its own row of dated drops. Label the same water
before the split and compare what becomes of it with and without
the push. Then try pouring at the same place **after** the split.
The two drops can now meet different water.

## Rules

**What does the same motion do under a different rule?**

Draw a hand path and set the motor schedule. Play both against the
ordinary pool and a copy with one rule changed. Start with the same
water, hand reserve and rotor state. Leave the contacts live. Show
the actual impulse, signed work, positive work charged, remaining
reserve and free rotor speed alongside the two films. A different
current changes what a moving hand can deliver.

### What if we repeat the motion?

Take History's edit back to the moving trial. Skip the hand motion at
tick 84. Join the original path one tick into the second stroke,
one thirtieth of the way along it, and finish on schedule. Keep the
same motor commands and free the axle at 0.75 s. Recompute each
push from the arriving water and the hand's remaining reserve.
The historygram now belongs to the new run.

Pause just before tick 85. In a third live run, give the edited hand
the unedited hand's `impulse` and `supplied` counters at that instant.
Leave the edited water alone. Resume ordinary recovery and charging.
Step once and compare the bars under the same hand.

| Moving trial at 120 Hz | Absolute hand impulse per unit density at tick 85 | Spill by 1.50 s |
| --- | ---: | ---: |
| Original motion | 0.05960 | 2.811 L |
| Skip tick 84, resume the path | 0.06555 | 3.105 L |
| Also restore the two counters once | 0.06054 | 3.413 L |
| Skip that push, replay later impulses in History | 0.05960 | 3.477 L |

The hand remembers the omission even before it feels the new current.
The one-time change to its reserve tests that memory. It leaves the
other live responses free to change. Compare the fraction of a common
earlier dose that escapes in each run.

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

In **Excursions**, **History** and **Rules**, try a drop above
two opposing currents. The upper half can carry dye to the right
while the lower half carries it to the left. The net flow can be zero.

Put a **Drop** control beside the playhead in every pool. Pause, aim
and preview the footprint. A tap gives one dose in milligrams. Holding
delivers a stated mass per simulated second. Record the time, position,
radius in metres, layer and mass. Apply once at the named tick before
contacts. Integrate a held pour over each tick. Seeking restores the
dye with the water and replays only doses due since the checkpoint.

Start with a uniform disk. For dose $M$ give each wet cell
$M$ times its overlap area divided by disk area. Leave any remainder
in the bottle and report it. A surface drop mixes immediately
through the upper half of each receiving cell. That is the
finest vertical placement this model supports. Offer a lower injection
as a separate control. Label it as such.

Store dye mass separately in each half of each cell. Divide by its
water volume in litres to read mg/L. Assume a dilute passive tracer
with negligible volume, buoyancy and momentum. It cannot change the
clock or the hand's reserve. Sinkage, buoyant plumes and the stirring
caused by a real jet lie outside this first model.

The existing [texture called `dye`](site/freeboard/view.js) paints
white strokes. Give the measured concentrations their own texture.

Show upper and lower concentrations separately on a common scale,
with units and a reading under the pointer. Label a column average.
Give the same dye state the same reading at any display frame rate.
Mark values beyond the colour scale. A bright pixel cannot tell us
how much dye left the pool. Keep a mass total beside the film.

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

Begin with zero explicit dye diffusion. The two layers mix internally
as each receives water. Track how much contrast that approximation
erases. If we add molecular diffusion or vertical stirring, give each a
separate coefficient, units, flux law, stability test and zero setting.
Velocity damping alone moves no dye.

### What would persuade us?

* Check a motionless patch in level water, uniform concentration on moving water,
  counterflow, a split tick, a rejected step and a corner emptying the
  entire upper half. With no new source, mixtures stay within the
  range of their donors. Compare all five water fields, steps, contacts
  and spill tick for tick with the undyed run.
* Balance the delivered mass against pool, coping, air and ground, or
  against pool and cumulative exits in a bare pool. Report residuals
  and any negative mass. Never count an exit again as a packet.
* In a sealed run after dosing, track $\sum V c^2$ for volumes $V$ and
  concentrations $c$. Mixing shares $v_i$ into a mean $c$ loses exactly
  $\sum_i v_i(c_i-c)^2$ from that sum. Report losses separately for
  sweeps and vertical exchange. Test the sweep alone in a uniform
  periodic current. Compare a smooth patch's centre, width and
  contrast with an exact shift.
  Repeat the hard and quiet trials with fixed physical footprints on
  finer grids and clocks. Report how much the recovered mass changes.
  Mark a difference between branches as unresolved if refinement
  changes it by as much as the effect itself.

### Which water supplied this spill?

Select a stretch of rim and a time interval. Scrub back to an earlier
stroke. Shade each half-cell by the fraction of its water that will
leave there during that interval on this run. Drop dye on a bright
spot, then on a dim one. Predict the recovered mass before pressing Play.

On a fixed water history with zero explicit diffusion, write each
accepted transfer as $d'=P d$ on dye masses. Column $j$ distributes one
donor's water among destinations, including what stays. Keep exits by
face and date as absorbing bins before any packet merging.
Start with ones on the chosen exits and zeros elsewhere. Apply $P^\top$
in reverse order, including refill and both sweeps. Recompute these
fractions from checkpoints. The water never runs backwards.

All weights must lie in $[0,1]$. Selecting all destinations must return
ones on wet donors. Multiply the weights by the earlier water volumes
and sum to recover the selected spill volume. Dot each dose with the
weights at its own date and sum to match a forward dye measurement.
This describes the numerical mixture. It gives no individual paths.
Recompute the weights if a push changes.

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

## Further experiments with the periodic equations

Keep these as candidates alongside the three pools. Give each a model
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

## When can someone try it?

First reproduce tick 72 in the [console workshop](examples/freeboard/toys.md)
and close the dye budget through one corner spill. Then give the three
pools one shared Waterworks interface outside Freeboard.
Let a person pin a date in their own run, choose the duration,
move a rim against the sealed record and request an open replay.
Mark where the wall was read and which branch supplied the reading.
A future computed from a saved tick belongs to that branch alone.

Check that closing the experiment returns the parked game unaltered.
Measure time and memory for repeated branches during sustained play.
Keep long runs off the animation loop. Compare any change to ordinary
play with the current pool on both the quiet and the hard trials.
