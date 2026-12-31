# A fold beside a filament

**How much of a thin strand can the bottle resolve?** Try
the last 0.80 seconds of the [Impulse gesture](README.md#play-impulse).
Keep explicit dye diffusion and unresolved vertical stirring out of
every trial. The water still has Freeboard's velocity damping. The dye
can still mix numerically when different concentrations enter one
half-cell.

These are code experiments. The player, ordinary pool, recorded films,
Excursion worker and source calculation keep their existing rules.
Run from the repository root with Deno 2. For an optional finer grid
use Node 24 and one process per scale.

```sh
deno run waterworks/compare.js hoop
node waterworks/refine.js 3 hoop
```

## Can the hoop fold a line?

At tick 84, before either contact, mark a horizontal line from
(9.05, 3.20) to (9.85, 3.20) m. Take 513 independent point samples
including the ends. Count strict side changes in launch order at
$x=9.375$ m. Repeat with the hoop detached from that tick onward.
The hand follows the same path and responds to the water it finds.
The ordinary hoop stays powered until tick 90 and then spins freely.

At launch there is one crossing. At tick 180 the attached surface
samples pass left, right, left, right. The three crossings lie near
$y=3.29$, $3.77$ and $4.07$ m. Joining only the two tips misses two
of them.

| Water | Grid | Surface length with hoop | Detached | Crossings with hoop / detached |
| --- | --- | ---: | ---: | ---: |
| Ordinary | 192 × 96 | 2.031 m | 1.502 m | 3 / 1 |
| Four faces | 192 × 96 | 2.004 m | 1.451 m | 3 / 1 |
| Four faces with fitted stress | 192 × 96 | 2.022 m | 1.479 m | 3 / 1 |
| Ordinary | 576 × 288 | 2.377 m | 1.816 m | 3 / 1 |
| Four faces | 576 × 288 | 2.386 m | 1.767 m | 3 / 1 |
| Four faces with fitted stress | 576 × 288 | 2.363 m | 1.792 m | 3 / 1 |

Using the upper-half velocity gives the same crossing counts in
all six pairs. This is a fold in projection. The lengths are sums
of sample chords. Only the samples have paths. A missing point
invalidates the length and crossing count. Neither self-intersection
nor a separated band of dye follows from three crossings.

## What fits in one cell?

In the same run put **1 mg in a 6 cm radius disk** at (9.82, 3.20) m
in the upper half. Its horizontal diameter, sampled at the fitted
surface velocity, grows from 12.0 to 79.6 cm on the ordinary grid
and 105.4 cm on the finer one. The near-wall placement matters.

The [witness](witness.js) also launches 1,804 points inside the disk
at the upper-half velocity. Both velocities are integrated over the
same local damping interval on every accepted water step. Read the
two principal RMS widths of the resulting point cloud. Round the
same points to cell centres **at the end only**, then read again.
Finally weight each upper cell centre by its remaining upper dye mass.

| Reading on ordinary water at 1.50 s | Long × short (cm), 192 × 96 | Long × short (cm), 576 × 288 |
| --- | ---: | ---: |
| Upper points | 18.19 × 0.60 | 21.41 × 0.94 |
| Same points at cell centres | 18.31 × 1.60 | 21.42 × 1.07 |
| Ordinary dye | 29.26 × 4.82 | 27.66 × 3.31 |
| Limited slope dye | 25.56 × 2.79 | 23.87 × 1.82 |

The launch point cloud is about 3 × 3 cm by this measure. A cell
is 5.21 cm across on the ordinary grid. Some of the apparent width
comes from reading cells at all. More appears during transport.
These are square roots of covariance eigenvalues. A curved thread
contributes to both. The points have equal votes and never change
layers. The dye follows water volumes and **can** change layers.
On the ordinary grid 7.65% of the limited dose finishes below.
Those differences include the effect of sampling different motions.

To see how fragile a direction can be, run `compare.js paths`. On the
ordinary grid 68.6% of the surface points, 21.0% of upper points and
31.3% of the ordinary dose finish right of the launch centre. Doubling
the point resolution preserves the disagreement. Moving one ordinary
row either way removes it. At three times the water resolution even
the mean surface displacement in $x$ changes sign, from +5.76 to
−6.14 cm. At five times it reaches −10.08 cm.
The [tests](witness_test.js) distinguish point sampling from resolving
the water.

## Can the bottle draw a shape we know?

```sh
deno run waterworks/deformation.js
node waterworks/refine.js 5 fold
```

Take the water solver out of the trial. Supply [prescribed transfers](deformation.js)
to the [ordinary donor](../site/waterworks/dye.js) and a
[limited linear reconstruction](reconstruct.js). Both spend the same
water. The latter fits a line to concentration, limits the endpoints
using the neighbours and integrates over the departing strips and
the interval left behind. At an extremum the slope is zero. During
a joint update the [four shares and the remainder](joint_dye.js)
use both slopes with one common mass budget.

Start from a uniform 1 mg disk of radius three ordinary cells
(15.625 cm). In ordinary cell coordinates centred on the pool,
move it 4.5 cells, give it a net quarter turn by three shears,
stretch it by $x'=x+3y$, or fold it by $x'=x+3|y|$. Then reverse
the stages. Each stage takes 0.15 s. Integrate the target shape
over the cells, including partial cells. Measure misplaced mass
as half the sum of absolute differences from the target.

| Trial | Ordinary at turn | Limited at turn | Ordinary on return | Limited on return |
| --- | ---: | ---: | ---: | ---: |
| Shift | 23.84% | 9.40% | 35.75% | 13.48% |
| Quarter turn | 35.09% | 18.08% | 48.84% | 23.78% |
| Stretch | 12.70% | 4.90% | 31.50% | 12.71% |
| Fold | 12.70% | 4.90% | 31.50% | 12.71% |

**The stretch and fold have identical errors and contrast.** To tell
them apart, sample across the arms. At $6 \le x < 7$ the folded disk
leaves $0 \le y < 1$ clear. Average the next two unit squares as well.
Entries are percentages of the original continuum concentration.

| Fold | Gap | Inner arm | Outer arm |
| --- | ---: | ---: | ---: |
| Exact | 0 | 73.99 | 63.99 |
| Ordinary | 5.49 | 59.28 | 48.28 |
| Limited | 0.107 | 73.31 | 68.97 |
| Ordinary at 5× | 2.47 | 68.41 | 62.11 |
| Limited at 5× | 0.018 | 73.72 | 63.77 |

The sharper rule puts **too much** in the outer square on the first
grid. Its cell contrast $\sum Vc^2$ can rise in a sealed trial. On
the ordinary grid, halving the time step improves its gap reading
and worsens its return error. A clean gap alone would reward the
wrong thing.

### Can we still ask which water filled the cup?

Use the ordinary bottle for [source weights](source.js). A limited
slope depends on the mixture. The [counterexample](mixture_test.js)
puts 1 and 2 mg in adjacent upper cells, with the second against the
wall. A tenth of the first cell's water enters the second. Each
dose alone has zero slope. Together the masses 0, 1, 2 give a unit
slope. The departing tenth carries an additional
$0.1(1-0.1)/2=0.045$ mg to the wall cell.

The two separate cup readings sum to 16.468127 µg. The mixed limited
dose gives 16.821015 µg on the same water, 2.14% more. All three
budgets close. One set of dose-independent weights cannot predict
both answers. Rerun the combined dose for that method.

## Can rotating the water change layers?

```sh
deno run waterworks/compare.js rotation
node waterworks/refine.js 3 rotation
node waterworks/refine.js 5 rotation
```

Start with a sealed, level pool one metre deep. In local coordinates
about the centre, prescribe upper velocity $(x,-y)$ at strain rate
1/s and its negative below. Rotate both together. A radial taper of
the stream function keeps the walls quiet. Difference the stream
function at the face ends. The signed face volumes then cancel in
each half, including through the taper. Put 1 mg in an upper disk
of radius 6 cm at the centre and wait 0.25 s.

### Keep the face flows prescribed

The exact lower reading is zero. In [ordinary transport](../site/freeboard/fluid.js)
each axis restores equal half depths separately. At zero degrees
the $y$ sweep sends dye down while the $x$ sweep can bring it up.
By then some of the marked water has already mixed with clear water.
The order alternates each tick. Replacing the dye rule alone leaves
this error in place.

In the core at angle $\theta$, each sweep at $n$ Hz has an imbalance of
magnitude $c/n$ with $c=|\cos(2\theta)|$. It sends a fraction
$a=c/(n+c)$ of the temporarily thicker half. For $0$ through $45$
degrees the lower fraction $p$ becomes $(1-a)^2p+a(1-a)$ if down
comes first, or $(1-a)^2p+a$ if up comes first. The
[recurrence](rotation_test.js) ignores the remote taper. Its small
step limit is $p'=c(1-2p)$. At zero degrees that gives
$(1-\exp(-0.5))/2$, or **19.67%**. Refining the clock preserves the
error. The prescribed split run gives 19.642% at 240 Hz and 19.667%
on the fivefold grid at 1200 Hz.

The [four-face trial](joint.js) reads both axes from one state.
It budgets outgoing water against the starting half, uses the sum
of directional speed bounds for the step and checks both provisional
depths. It combines both momentum balances and transfers water,
momentum and dye between layers once. At each of the three angles
it leaves less than $10^{-14}$ mg below in the prescribed control.
[Converging flows](joint_dye_test.js) still send dye down, and
reversing them sends it up. The old accepted sweeps already used
different water states, so their exchanges cannot simply be cancelled
after the fact.

### Let the water evolve

Initialize the momenta from the same faces, then let the solver run
freely. The result no longer has an exact lower target. Keep the
ordinary donor dye throughout. All four solvers take 60 accepted
steps on the ordinary grid, 180 at 3× and 300 at 5×.

| Percentage of dose below | 0° | 22.5° | 45° | Gap at 1× | Gap at 3× | Gap at 5× |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ordinary split | 17.647 | 13.231 | 0.399 | 17.248 | 17.166 | 17.127 |
| Four faces | 4.944 | 2.575 | 0.394 | 4.550 | 4.524 | 4.491 |
| Four faces with constant halves | 0.521 | 0.463 | 0.412 | 0.109 | 0.082 | 0.066 |
| Four faces with fitted stress | 2.721 | 2.642 | 2.550 | 0.171 | 0.110 | 0.084 |

Angles show the ordinary grid. Gaps are 0° minus 45° in percentage
points, computed before rounding. Relative motion also changes.
Inside 35 cm, the volume-weighted RMS speed difference between
halves starts at 0.505 m/s. It ends at 0.311 and 0.424 m/s for the
ordinary pair and 0.439 and 0.435 m/s with fitted stress.

### Where does the second angle effect come from?

The ordinary solver integrates the **square** of a fitted velocity
profile in the normal direction. For the transverse flux it multiplies
half means. Use one profile for both. In `JointSlabs` velocities
are constant in each half during transport. In `FittedPool`, obtain
the fitted product from the normal stress $Q$ by polarization,

$$
\overline{uv} = \frac{Q(u+v)-Q(u-v)}{4}
$$

where $Q$ here is the mean square within a half. Subtract the
product of the means already carried by the tangent donor and add
the average of the adjacent covariances times depth at the face.
[Direct integration](covariance_test.js) checks the signs and both
halves. A mirror cancels the face correction. In the wall pulse test
the missing face leaves an angular moment that cancels in the interior.

There is an independent test **before the first spill or damping**.
Write the core velocity as $v=Ar$. The matrix has trace zero and
$A^2=I$, so the divergence of $v\otimes v$ is $r$. Project the first
momentum change on $-r$, divide by step duration and the sum of
$|r|^2$ over the central disk. For the fitted profile the mean and
half-difference coefficients should be $5\pi^2/32$ and $\pi/8$.
The fitted trial gives **1.542126 and 0.392699** at each angle.
Constant halves give **1 and 0**. The mixed rule on four faces
gives **2.084251 and 0.785398** on the axes, **1 and 0** on the
diagonal. The normal terms account for $2\cos^2(2\theta)$ of
the radial projection, so a mismatch between the two rules survives
refinement. Angle agreement alone cannot select a vertical profile.

## Does the spill comparison survive?

```sh
deno run waterworks/compare.js corner
deno run waterworks/compare.js overlap
deno run waterworks/compare.js paths
deno run waterworks/compare.js cut
deno run waterworks/contact_clock.js
deno run waterworks/endurance.js
```

The [moving trial](experiment.js) marks the ordinary gesture at tick
84. Keep the 1 mg upper dose and 6 cm radius fixed in metres through
tick 180. At (8.95, 4.50) m the ordinary dye has an RMS radius of
24.53 cm, the limited dye 16.14 cm. Both put about 23% below.
The two differ much more at the rim in the **Corner** trial at
(9.85, 4.85) m. At 1×, 3× and 5× the ordinary recoveries are
0.429 µg, 0.000223 µg and 0.000000399 µg. Limited recovery starts
at 0.00550 µg and falls below $10^{-12}$ µg on both finer grids.
Meanwhile the spill grows from 2.811 to 5.433 to 6.243 L.
Treat tiny positive traces as unresolved. The refinement changes
both water and dye.

The [clock trial](contact_clock.js) keeps the hand and hoop at
120 Hz and varies the requested water step. Each controller reads
its own water. The early rows require extra stability subdivisions.

| Water Hz | Ordinary litres | Four faces | Fitted | Accepted steps in the same order |
| ---: | ---: | ---: | ---: | --- |
| 120 | 2.811 | 1.610 | 1.927 | 284 / 397 / 397 |
| 240 | 1.576 | 1.607 | 1.924 | 360 / 434 / 433 |
| 480 | 1.137 | 1.156 | 1.417 | 720 / 720 / 720 |
| 960 | 0.961 | 0.969 | 1.203 | 1440 / 1440 / 1440 |

Omitting the first hand interval of the second stroke on the ordinary
clock adds 0.295, 0.235 and 0.261 L respectively with responding
contacts. The [four-second trial](endurance.js) repeats eight
strokes and reverses the powered hoop each second. All nine standard
runs finished with positive depths and a volume discrepancy below
$10^{-9}$ m³ at each accepted step. Raising water frequency from
120 to 480 Hz with fixed contacts reverses the spill ranking there
too. This checks those inputs for a finite time.

**Next try to break the fitted trial.** Move a smooth strain to a
mirror, refine its wall torque and compare the first acceleration
again. Keep contact cadence fixed while refining both grid and water
steps, then vary contacts alone. Require the crossing count, width,
exchanged mass and spill to answer separately. Leave the ordinary
solver and source bottle in place while those tests remain open.
