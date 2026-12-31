# Freeboard

[Freeboard](https://protonk.github.io/a-pulso/freeboard/) is an experiment
with a returning wave. The surface and the water below it can carry
different currents. The solver advances both, even after the last touch.

In [the sealed strip](https://protonk.github.io/a-pulso/freeboard/?strip),
ask for the wave at any date. At 1.63 seconds push it forward and watch
the energy reading. [The calculation and checks](sealed.md) use a linear
standing wave in the same pool scene. The ordinary game below uses
numerical sweeps and can spill.

In the console [open one end of the strip](wall.md). Compare the water
released by two waves with matching launch readings. Then measure how
much a release still lowers the surface after the outlet closes.

[Throw water into a corner](outlet.md) to try the immediate part of
that response on the two-layer grid. The two pools use the same hand
and hoop commands. Compare the effect of the outlet with the effect
of halving the time step.

To play locally, run `python3 -m http.server --directory site` from the
repository root and open [the pool](http://localhost:8000/freeboard/) in
a browser with WebGL 2. The [page](../../site/freeboard/) uses [motion.js](../../site/motion.js)
to advance the currents. The [Lean guide](../Water/README.md) follows
that calculation from the proof into the browser.

If the water blinks or shows patches, compare the [ordinary pool](https://protonk.github.io/a-pulso/freeboard/)
with [the same pool without canvas antialiasing](https://protonk.github.io/a-pulso/freeboard/?aa=0).
Try a stroke in the middle of each. Whether the hint disappears and
whether a wave reaches the wall are useful observations alongside the
phone model and browser. Both links use the same water and touch controls.

[A three-column collision](stress.md) compares the stresses in the
ordinary pool with a control that holds each half-column uniform.

The optional [station experiment](station.md) uses the same solver.
At a single cell we can replay a recording on a different current, or let
the surrounding water participate again. The two answers can differ.
A [test stroke](touch.md) checks an estimate of the current using only
local readings and the calibration of the hand.
[One pool](control.md) can supply its own control. A packet that goes
over the rim can also tell us about the current it left behind.
The [toys entry](https://protonk.github.io/a-pulso/freeboard/?toys)
exposes `freeboard.toys` in JavaScript only. See the [developer guide](toys.md)
to run the hoop, write a toy or put everything back.

[Two taps](toys.md#which-way-will-the-water-go) let you predict motion
from unsigned readings and see a later surface reading cancel within
one tick. [A current one cell away](toys.md#how-long-can-a-cell-stay-still-beside-a-current)
lets you compare the first tick with a nonzero reading and the first
with a speed of at least 1 mm/s. [The moving probe](toys.md#do-the-currents-run-together)
uses seven unsigned speeds to tell whether two surface currents run together.

## Catch the reflection

Run `node examples/freeboard/check.mjs` with Node 22.7 or later. The script uses the browser's solver
and surface sampler. It sweeps 18 delays. At the midpoint of the long axis,
push from y = 4 to y = 1 in 0.32 s. Reverse that path at the indicated time
from the **start** of the first push. Each stroke alone stays inside.

| Delay (s) | Peak above rest through 3.5 s (cm) | Escaped by 3.5 s (L) |
| ---: | ---: | ---: |
| 0.75 | 33.5 | 0 |
| 0.85 | 33.5 | 0 |
| 1.25 | 43.0 | 7.175 |
| 1.35 | 44.4 | 8.618 |
| 1.45 | 42.5 | 5.357 |
| 1.75 | 33.5 | 0 |

At 1.35 s the second push follows the returning crest. Water crosses
the near wall while the rest of the wave reflects. By 10 s all 8.618 L
have landed. The 0.75 s and 1.75 s runs stay dry outside through 10 s.
The litre counts describe this discretization at this resolution.

The checks also cover equilibrium, four reflected pulses, an oblique corner
impact with and without overflow, all 576 boundary samples, input resampling,
30–144 Hz playback, held reversals and sustained circles. We run 220 rapid
strokes both with normal limits and with full strength artificially restored
every 150 ms to stress the solver. The initial inventory is 56 m³.
The tests allow an absolute discrepancy of 10⁻⁹ m³. The largest measured
discrepancy was below 4 × 10⁻¹² m³.

Run `node examples/freeboard/contact.mjs` to exercise the projection,
entry and exit, taps, two concurrent contacts, held flicks and replay of samples
delivered at frame boundaries. This second check uses the moving mesh,
including a crest above the resting hit plane, at desktop and phone sizes.

## Four circles and a lift

Trace a circle in the middle of the pool, about three fifths of its
width across. Make four turns in six seconds and lift. Watch the hollow
in the middle and the water still travelling around it.

Run [`node examples/freeboard/circles.mjs`](circles.mjs) for a measured
version. The hand follows a circle of radius 1.5 m, sampled 60 times a
second. The player uses the mean square of the fitted current for
normal transport. The control holds each half uniform during that
calculation. Both fit the same two cosines for mixing and for readings.

At the lift, make a copy of each pool and switch its transport rule.
All four continue without the hand. At 64 equally spaced points on
the original circle, take the signed surface velocity along the path
and average. Here are the readings in mm/s at 120 ticks per second.

| During the stroke | After the lift | 0.5 s later | 1 s later | 2 s later |
| --- | --- | ---: | ---: | ---: |
| Player | Player | 801.9 | 706.3 | 583.9 |
| Player | Control | 804.8 | 707.2 | 577.8 |
| Control | Player | 785.9 | 690.5 | 574.3 |
| Control | Control | 789.2 | 691.7 | 567.9 |

Comparing entire runs, the player gives the faster current at all three
dates. Now hold fixed the water at the lift. From either starting pool,
using the player's rule after the lift gives a **slower** current at
the first two dates and a **faster** one at the third. The ordering
repeats at 240 and 480 ticks per second on this grid. The gesture
is fixed during preparation. The push it delivers depends on the water.

## What would a depth average miss?

Run `node examples/freeboard/layers.mjs`. Stop the 1.35 s pair at
1.675 s. Both strokes have finished. No water has escaped. Make three
copies with the **same height and depth-averaged velocity in every cell**.
There is no further push.

1. **Keep** both currents.
2. **Swap** the two layer averages. This preserves the sum of the two
   layers’ kinetic energies. It changes the energy of the continuous
   cosine profile reconstructed from those averages.
3. **Reflect** both current vectors across the line of their mean.
   Where the mean vanishes, reverse both. This preserves both energies.
   It even preserves the [speed at every depth](../Water/README.md)
   in each column, while changing directions.

| At release | Two-layer kinetic energy | Profile kinetic energy | Escaped by 3.5 s (L) |
| --- | ---: | ---: | ---: |
| Keep | 2.1567 | 2.3287 | 8.618 |
| Swap | 2.1567 | 2.6728 | 8.979 |
| Reflect | 2.1567 | 2.3287 | 8.521 |

The two energy columns use unit density. The first assigns a constant
velocity to each half. The second integrates the squared speed of the
two cosines through the depth, with the same factor of one half.

**When does the difference first appear?** After the swap the mean
momenta differ on the first tick, the heights on the second. The rim
is still dry. This remains true with vertical mixing disabled from
release. The heights initially see the same total discharge, while
the normal momentum flux already uses the mean square of the fitted
current. [Interchanging the two halves](../Water/README.md#what-averaging-loses)
usually changes that square. Without mixing the three pools spill
10.292, 11.877 and 10.200 L respectively.

**Which way does it go?** Reflection reduces the spill in that trial.
Try the same 0.32 s strokes from (3, 4) to (4, 1) and back, starting
the return at 0.95 s. At 1.275 s the rim is dry. Both edits now
*increase* the spill, from 2.644 L to 2.692 L for the swap and
2.747 L for the reflection.

These edits are experiments on the solver state. A hand on the screen
cannot simply exchange the layers. The glints can also reveal differences
in surface velocity that the height and depth average miss.

## Can two pools agree on every isolated column’s future speed?

Run `node examples/freeboard/direction.mjs`. Start with a flat surface and
zero mean velocity in every cell. Give the upper half the velocity

$$
C_\pm = 0.05\,(\sin(kx)\cos(ky),\ \pm\cos(kx)\sin(ky)),
\qquad k=n\pi/5,
$$

and the lower half its opposite. The minus field circulates with zero
divergence. The plus field is a gradient. Flipping that one sign leaves
the speed at every depth unchanged throughout each [isolated coast](../Water/README.md).
Connect the columns and even the heights tell the cases apart. The
first two readings are root mean squares over the pool one second later.

| $n$ | Upper current | Elevation from rest (mm) | Depth-mean speed (mm/s) | Response ratio |
| ---: | --- | ---: | ---: | ---: |
| 1 | Circulation | 0.047 | 5.675 | 0.1606 |
| 1 | Gradient | 1.367 | 0.463 | 0.1152 |
| 2 | Circulation | 0.060 | 5.222 | 0.1478 |
| 2 | Gradient | 0.199 | 0.463 | 0.0212 |

The ratio compares the later depth and mean velocity with the initial
contrast. With resting depth $h_0$ and depth-mean velocity $U$, it is

$$
\sqrt{\frac{\sum (g(h-h_0)^2+h_0 |U|^2)}{\sum h_0 |C_\pm|^2}}.
$$

The sums run over cells. At $n=2$ the two ratios differ by a factor of
about seven at the same wavelength and initial speed. Both pools stay inside
the rim. The initial fields here are prescribed directly.

## How much does the timing tell us?

Run `node examples/freeboard/compare.mjs`. Give the hand a uniform push
through the depth and keep one current per cell. Fit its damping rate at
rest to the original 1.35 s spill, then leave that rate fixed.

| Position along pool (m) | Delay (s) | Two layers (L) | One current (L) |
| ---: | ---: | ---: | ---: |
| 5 | 1.25 | 7.175 | 6.349 |
| 5 | 1.35 | 8.618 | 8.618 |
| 5 | 1.45 | 5.357 | 5.885 |
| 2.5 | 1.35 | 19.093 | 23.017 |

One rate (0.12666 per second) captures much of the timing at the centre.
Move the same gestures halfway to the end wall and the predictions
differ by nearly four litres. The gestures agree across models. The hand
responds to the water, so the delivered impulses can differ.

The absolute amounts are sensitive to the numerical scheme. On the
same 192 × 96 grid, running the central pair with physics ticks of
1/120, 1/240 and 1/480 s gives 8.618, 3.507 and 2.017 L in the two-layer
pool. This changes both the input sampling and the fluid steps. Changing
the display frame rate leaves the browser’s physics tick at 1/120 s.
The comparisons above concern that discrete pool.

## Can the surface run back down a crest?

Run `node examples/freeboard/crests.mjs`. Two strokes approach the
centre from opposite sides and stop at 0.2 s. The two ridges part.
On the back of one ridge at tick 67, cell (93,36) stands 9.49 cm above
rest. The height decreases towards positive $y$. The following signed
components are in m/s along that axis.

| Lower half | Upper half | Mean | Reconstructed surface |
|---:|---:|---:|---:|
| −0.466 | −0.060 | −0.263 | +0.280 |

The top runs downhill towards the middle while both layer averages
point away. This measures horizontal motion on a changing graph. It
does not establish overturning or dissipation. [The column calculation](../Water/README.md#which-way-does-the-top-go)
explains the reversal and gives a counterexample to inferring it from
the two averages and total energy alone.

To see the collision in [the player](https://protonk.github.io/a-pulso/freeboard/?dev),
pause at the high crest with this console command.

~~~js
freeboard.replay([
  [0, 0, 5, .72, true, 0], [0, .2, 5, 2, false, 0],
  [0, 0, 5, 4.28, true, 1], [0, .2, 5, 3, false, 1]
], 43 / 120)
~~~

The next two lines advance to the return and read the column.

~~~js
freeboard.advance(24 / 120)
freeboard.inspect(93.5 * 10 / 192, 36.5 * 10 / 192)
~~~

What does the picture leave out? At the highest cell at tick 43 the
rise is 33.61 cm. Sample the drawn triangles at that same point. The
original 48 × 24 mesh gives 31.55 cm, the current mesh 33.00 cm
and a fixed 96 × 48 mesh 33.33 cm.
The same push in metres keeps the physics independent of the triangles
used for picking.

A separate test starts with a 1 mm cosine ripple and zero current.
Project the heights at all cell centres onto the original cosine.
Each entry is a fraction of the initial amplitude.

| Wavelength | Original | Current | Fixed 96 × 48 | Solver alone after one tick |
|---|---:|---:|---:|---:|
| 1.25 m | 0.907 | 0.907 | 0.971 | 0.982 |
| 0.3125 m | 0.203 | 0.206 | 0.621 | 0.735 |

The three meshes sample the initial state. A tiny ripple barely activates
the extra geometry in the current mesh. The last column uses the stored depths
after 1/120 s. These fractions depend on the grid and the phase of the
ripple. They measure neither a physical decay rate nor the fraction of
energy lost.

### Follow the water as the ridge passes

Run `node examples/freeboard/traces.mjs`. From tick 67 to 83, follow
a tip of a bright fleck near (93,36) and the ridge on the same cross
section. The ridge retreats from $y=1.78$ to $1.27$ m. Meanwhile the
tip advances towards the middle. The height of the water at the tip
drops by about 10 cm. The camera sees a combination of these motions.

The script reads tip positions on the water to the nearest centimetre.
In the player `freeboard.marks` gives a copy of the marks with stable
IDs, endpoints `a` and `b`, and ages in simulation seconds. These are
simulation coordinates. Inferring a tip's identity and position from
screen pixels is a further question.

At tick 67 add a passive point at the midpoint of the two tips.
Give it the same transport rule. At tick 83 its distance from the
new midpoint is about $0.028$ mm. This comparison uses unrounded
simulation coordinates. Only the tips travel in the original mark.
In the uniform control the third point stays at the midpoint to
within $10^{-13}$ m even as the current reverses.

A current can reverse during a tick. The script starts with a column
whose surface runs forwards for three quarters of a tick, then backwards.
The tip travels forwards overall. Sampling just the last velocity would
send it backwards.

For each accepted substep, hold the sampling point at the old tip.
After transport and spill, each of its four neighbouring columns supplies
the [average over its viscous step](../Water/Travel.lean), using its
own depth and mixing rate. Interpolate the averaged momenta and divide
by interpolated depth. Call the resulting mean and contrast $m_i,s_i$.
Move the tip, then sample afresh. Summing these moves gives

$$
y_N-y_0=\tfrac{\pi}{2}\left[(\sqrt2-1)\sum_i m_i\Delta t_i+
\sqrt2\sum_i s_i\Delta t_i\right].
$$

[Surface.along](../Water/Surface.lean) gives the identity under the
stated stepping rule. Rounding costs one centimetre across the trip,
however many positions lie in between. The two rounded positions
give +4 cm (1.89 to 1.93 m). The unrounded trip is +4.03 cm.
With the means rounded to mm/s the integrated mean is −1.945 cm.
Even allowing for both meters, the integrated contrast along the path
is positive. This reading combines a tracked mark with a mean meter.

The distinction matters for interpreting a white cap. The slivers can
stretch, turn, converge and slip back down a ridge. A single depth
per location prevents the surface folding over. No breaking criterion,
air entrainment or energy loss is inferred from the light.

## Does the hidden current come back?

Run `node examples/freeboard/fifth.mjs` or try
`freeboard.toys.fifth()` with toys enabled. The water from the
two approaching strokes supplies the profiles at tick 67. Inside a disk
of radius 45 cm around (93,36), replace the $y$ coefficients $(a,b,0)$ of
the first, third and fifth cosines by $(a,8b/17,-15b/17)$. Each column
keeps both layer averages and its integrated kinetic energy. At the centre
the top goes from +0.280 to −0.454 m/s. The two branches receive the
same subsequent stroke from (4.2,2.4) to (5.7,1.5) in 0.2 s. Water affects
the impulse delivered by that gesture.

Here are the differences at the centre after half a second, edited minus
original. The isolated reading uses the starting depth and no further input.

| Program | Mean along $y$ (mm/s) | Rise (mm) |
|---|---:|---:|
| Isolated column | +18.959 | fixed depth |
| Pool, `{push: false}` | +6.746 | +0.869 |
| Pool, default stroke | +7.102 | +0.010 |

The experiment carries one extra number $q$ per column. Its actual $y$
profile has coefficients $(a,b+3q,5q)$ where $(a,b)$ reconstruct the two
stored moments. The [checked local coast](../Water/Fifth.lean) multiplies
$q$ by $e^{-25t}$ and adds $2q(e^{-25t}-e^{-9t})/\pi$ to the ordinary
mean update, using the incoming $q$. The contrast correction is
$-(1+\sqrt2)$ times this addition. Every positive local coast makes a
nonzero $q$ detectable in the mean.

Horizontal transport is an experimental choice. Each face carries $q$
with the donor water using the total mass flux. A spill removes its
volume share. The hand and exchanges update the two moments, leaving $q$
unchanged. The fifth mode influences neighbouring cells through the
changed moments. There is no separate three-mode pressure or stress law.
The initial energy match concerns the full profile. Freeboard charges
hand work on the two layer averages throughout, so this experiment
supplies no energy balance for the extended system.

## What moves

- **Pool.** [fluid.js](../../site/freeboard/fluid.js) keeps depth, total
  horizontal momentum and the difference in momentum between the two
  halves of each column. The grid has 192 × 96 cells in a 10 × 5 m basin.
  The normal momentum flux uses the mean square of the fitted current
  in each half under a shared hydrostatic head. Opposing currents can
  transport momentum even at zero mean velocity.
  After each directional sweep, the thicker layer transfers its
  surplus at its provisional velocity, restoring equal thickness.
  For the fixed fractions see [Audusse, Bristeau, Perthame and
  Sainte-Marie, (2.27)–(2.30)](https://numdam.org/item/10.1051/m2an/2010036.pdf#page=6)
  with $l=1/2$. Their [display after (5.110)](https://numdam.org/item/10.1051/m2an/2010036.pdf#page=23)
  selects the same donor but uses its earlier velocity $u^n$.
  With the mass sign of [equation (2.11)](https://numdam.org/item/10.1051/m2an/2010036.pdf#page=4),
  [equation (2.23)](https://numdam.org/item/10.1051/m2an/2010036.pdf#page=5)
  selects the receiver.
  The [face calculations](../Water/README.md#cross-a-face) use Rusanov-type
  dissipation in the normal flux and carry the upwind tangential
  velocity of each layer. Sweep order alternates. Ticks last
  1/120 s with shorter substeps for the directional Courant limit of 0.76.
- **Vertical mixing.** With depth fixed, the two layer averages select a
  first and third cosine. Each [unforced step](../Water/Column.lean)
  damps both modes, with zero velocity at the bed and zero shear at the
  surface. At the resting depth of 1.12 m the slow mode decays at 0.09 per
  second. In one cell above a scuff in the glaze near the wall, we let
  both modes decay 10% faster. A hairline on the wall above it is
  visible in the glaze only. The wall stays sealed and the bed stays
  level. [Repeat the return stroke](scuff.mjs) with and without the
  local change in mixing. These rates are model parameters.
  Horizontal smoothing comes from the numerical fluxes.
- **Hand.** Intersect the last drawn triangles with a viewing ray, accounting
  for the near walls. Track each contact on a horizontal plane through the
  hit until it leaves the water or pauses. This keeps a passing crest from
  moving a parked finger. Buffer one solver tick (8.3 ms). Sample a
  stroke at tick boundaries and integrate velocity relaxation along each
  chord under a smooth elliptical footprint. The push follows the first
  cosine in depth, so its upper increment is larger. The work calculation
  charges both layers. Slow motions have a narrower reach. At the
  end of a long sweep the remaining impulse acts close to the fingertip,
  leaving a narrow wake. A straight sweep from rest has
  at most 6.5 absolute impulse and 3.3 positive work per unit density.
  The shared reserve recovers after 75 ms of rest, or progressively as
  the path turns away from its recent heading. Lifting gives no extra
  strength. In T seconds even repeated reversals can use at most
  6.5 + 12T impulse and 3.3 × (1 + 12T/6.5) positive work. Holding a
  finger still adds no energy. A quick tap (at most 250 ms and two CSS
  pixels of travel) gives a small outward push on release within a
  radius of 25 cm. It draws on the same reserve as a drag.
- **Wall.** Mirror the normal momentum, then remove only the discharge over
  the 1.46 m crest. For excess depth H > 0, critical depth is 2H/3 and
  outgoing speed is √(2gH/3). Their product gives volume flux per metre.
  Outflow leaves the top layer with this normal speed and its own
  tangential velocity. Water from the lower half replaces half the lost
  depth. Both faces at a corner share the same head and available volume.
  This follows the separation between [reflection](https://anuga.readthedocs.io/en/latest/setup_anuga_script/boundaries.html)
  and [weir discharge](https://anuga.readthedocs.io/en/develop/setup_anuga_script/riverwalls.html)
  in ANUGA, simplified to a permanently free outfall.
- **Runoff.** [runoff.js](../../site/freeboard/runoff.js) collects each
  face’s discharge over one tick. The coping drops 1.6 cm in 34 cm. Gravity
  accelerates the packet across this slope before horizontal launch and
  ballistic flight. Landing transfers volume and
  horizontal momentum to a 10 cm donor-cell grid with gravity, friction
  and a pinned film. A centred pressure gradient misses alternating
  deep and shallow rows. Each cell also sends mobile water and its
  momentum to shallower neighbours across their shared faces. This
  uses at most 12% of the mobile depth, reserved in the donor step.
  The closed outer boundary is about 4 m from the pool. Reset is the
  only refill.
- **Picture.** Each edge of the irregular 48 × 24 mesh has a shared
  midpoint. In calm water it lies on the edge. As the slope or bend
  increases it approaches the bilinear depth sample. Extra triangles
  at the walls retain every boundary face. Contacts use the same surface.
  Facets reflect the sky. Curvature brightens crests. [Flecks](../../site/freeboard/traces.js)
  appear with convergence on a wave, steep slopes or opposing surface
  and bulk motion. Both endpoints follow the signed horizontal surface
  velocity over each accepted substep. Their positions survive redraws.
  Their density, shape, initial orientation and fading are visual choices. They carry
  no water or momentum. Over the rim, [the falling sheet](../../site/freeboard/sheets.js)
  joins nearby packet trajectories. Its tears and drop shapes are
  drawing choices. The packets determine where the water lands.

This hydrostatic approximation smooths short waves. It omits vertical
acceleration, overturning, submerged weirs and feedback from puddles. It
has no calibration against a real pool. The pool has a free surface and
walls, outside the scope of the periodic lifetime theorems.

## Developer controls

Append `?dev` to the page URL. In the console, `freeboard.inspect(x,y)`
reports depth, mean velocity, the two layer averages (`upper`, `lower`),
the reconstructed surface velocity (`surface`), local energy, pool
energy relative to rest, shear energy,
peak height, flux, inventory, tick and frame timing, impulse and work.
Coordinates are metres from the far corner. Energy and work use the two
layer averages and unit density.
`freeboard.pool.boundary` holds m³/s by face, ordered far, right, near,
left. Compare `?dev&mesh=alternate` and `?dev&mesh=grid` for coarser meshes.

After dragging, save `const path = freeboard.record` before Reset.
`freeboard.replay(path)` runs it again from rest. An optional second argument
advances to a time in seconds and pauses. Each event contains its arrival
tick, simulation time, x, y, an action and an optional contact slot
(0 or 1). The action is `true` to start a path, `false` to extend it or
`'tap'` for the quick release of an existing contact. Both contacts
share one reserve. The fields `impulse`
and `supplied` report used capacity, while `totalImpulse` and `totalSupplied`
accumulate absolute impulse and positive work since Reset.

```js
const pair = [[0, 0, 5, 4, true], [0, .32, 5, 1, false],
              [0, 1.35, 5, 1, true], [0, 1.67, 5, 4, false]]
freeboard.replay(pair, 2.05)
freeboard.inspect(5, 5)
freeboard.advance(.82)
freeboard.pause(false)
```
