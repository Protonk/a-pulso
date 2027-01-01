# The Freeboard calculation in Lean

The pool uses a motion we know to take one step inside a larger
calculation. Lean runs when we prepare [motion.js](../../site/motion.js)
and [reading.js](../../site/freeboard/reading.js). The browser evaluates
ordinary JavaScript.

## A sealed strip

In [the standing wave from the lab edition](../../paper/README.md#older-calculations)
the browser reads a whole linear evolution from its launch. Use
`import Freeboard` and the following entry points alongside
[the equations and experiments](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/sealed.md).

| Operation | Lean |
|---|---|
| Read or restart the strip | [`Water.Strip.flow`, `flow_add`, `normalized_flow`](Strip.lean) |
| Control the error of a proposed trajectory | [`Water.Strip.evaluator_error`](Strip.lean) |
| Integrate a depth mode over either the upper half or the whole column | [`Water.StripDepth.average`](StripDepth.lean) |
| Extend a list with initially still modes | [`Water.StripSpeed.omitted_speeds`, `retained_error`, `elevation_error`](StripSpeed.lean) |
| Change a mode, pair two kicks or follow a white tip | [`Water.StripContact.kick_work`, `paired_work`, `flow_path`](StripContact.lean) |
| Compare the two launches in §2.10 | [`Water.StripRim.same_kick`, `height_derivatives`](StripRim.lean) |

The browser uses the same pressure and damping coefficients at every
date. The generated expressions cover depth weights, coupling, decay
and contact arithmetic. The eigenvector calculation, rounding checks
and the search for a first encounter with a level live outside Lean.

## One open end

Try [the outlet and its independent checks](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/wall.md).
The guide derives the response to a release and supplies the
coefficient identity used by `Water.WallVolume`.

Read [Water.Wall](Wall.lean) with `import Freeboard`. For a finite
list of depth modes, `characteristic` and `arrival_eq` carry
$P=Q+c\eta$ up to the right wall along a regular segment. Once
$P$ arrives, the wall sees `level c P q` and sends `reflected P q`
back. With a continuous nondecreasing outlet law `f`, `solve` gives
a unique $q=f((P-q)/c)$. The absolute residual of a trial discharge
bounds its error at fixed $P$ by `residual`.

For the free outlet see `wall_solve`, `opening` and `overestimate`.
The latter compares answers with **the same incoming value**.
`power_balance` and `volume_balance` integrate local rates at a fixed
time. All require the stated regularity where appropriate. Obtaining
the entire incoming history from a launch is a separate problem.

[Water.WallCutoff](WallCutoff.lean) takes limits of the response
formulas. Compare `full_high` and `cutoff_high`, then `full_low`
and `cutoff_low`. The derivation of the transforms and their
inversion are by hand.

[Water.WallOpening](WallOpening.lean) takes the local law, a transverse
opening and a smaller past debit as inputs. `Launch.diagnostic_limit`
recovers the coefficient of the current discharge. In
`Launch.contrast_limit` compare with discharge at the actual sealed
level. `Launch.quadratic` includes the extra premise needed to use
the tangent there. The corresponding first-opening calculation
does not apply at a reopening with an earlier debit.

[Water.WallVolume](WallVolume.lean) treats a reconstruction from
dated releases. Given the distance derivative rule for the propagation
coefficients and a primitive of the discharge, `transport_deriv`
derives the moving average in the surface drop. Given a continuous
drop and the primitive's distance derivative, `volume` adds the
reflected paths and recovers the released volume. These results
apply to exact arithmetic. They leave the coefficient construction,
time approximation and floating-point calculations to be checked.

[Water.WallWork](WallWork.lean) compares two runs with a common linear
drop operator and a common nondecreasing outlet law. `compare` bounds
the work of the signed discharge difference by the work against the
change in the sealed input. Given a quadratic lower bound on that work,
`stability` controls both the squared differences and the square of
their sum. [The bound for this strip](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/signed-work.md)
is derived by hand.

## Start from the red bead

Use [`import Freeboard`](../Freeboard.lean) for the pool proofs.
For the column alone `import Water` is enough. The [lab edition](../../paper/README.md#older-calculations)
[station](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/site/freeboard/station.js) describes an isolated
column with depth $h$ metres. The two entries in a
[`Water.Station.Reading`](Station.lean) are velocities in m/s.
Their sum and difference are the upper and lower layer velocities.

| In the pool | In Lean |
| --- | --- |
| `red.m`, `red.s` | `p : Freeboard.Reading`, the ordered pair of mean and half-difference |
| `red.contact`, `toys.coast(red, 0).a` | `Freeboard.saved p h rate` gives their exact relation. |
| `toys.coast(red, seconds).surface` | `Freeboard.coast` gives attainment, the evolved state, both measured velocities and the signed surface velocity. |
| `toys.step(red, t)` | `Freeboard.step t p` gives the two velocities. `Freeboard.evolve` and `Freeboard.surface` use local time $t$. |
| `toys.play(red, events)` | `Freeboard.play events p` gives the two final velocities. `Freeboard.discounted` gives the discounted payoff. |

The clock is $t=\mathrm{rate}\,\mathrm{seconds}/h^2$. Use the saved
`mixing` rate when present. Otherwise the browser uses $0.09(1.12)^2$,
as in this client for the red bead. The formulas are for exact real
arithmetic in the fitted column.

```lean
import Freeboard

open Toromi Toromi.Lifetime Toromi.TorusSeries
open Real

-- In toys.coast(red, seconds) use h = red.h and p = (red.m, red.s).
example (p : Freeboard.Reading) (h seconds : ℝ)
    (hh : 0 < h) (hs : 0 ≤ seconds) :
    let t := Freeboard.clock (0.09 * 1.12 * 1.12) seconds h
    let q := Freeboard.step t p
    let v := PeriodicIVP.flow.value (Freeboard.state p) t
    t ∈ (flowPrefix (Freeboard.state p)).attained ∧
      (velocity v.val 2 ![0,0,0]).re = Water.surfaceVelocity π (√2) q.1 q.2 := by
  obtain ⟨live, _, _, read⟩ :=
    Freeboard.coast p h (0.09 * 1.12 * 1.12) seconds hh (by norm_num) hs
  exact ⟨live, read⟩
```

## Advance part of a simulation

[Freeboard](https://protonk.github.io/a-pulso/freeboard/) needs a new
answer after every stroke. At one stage of the update, the
[solver](../../site/freeboard/fluid.js) holds each column's depth $h$
fixed. It has the average horizontal velocities in the upper and lower
halves. For either horizontal component, what currents should replace them
a short time later?

Measure the angle $x$ downwards from the surface to the bed, from zero
to $\pi/2$. A profile $a\cos x+b\cos(3x)$ has zero derivative at the
surface and vanishes at the bed. Any two half-column averages determine
such a profile. On the periodic extension the velocity is perpendicular
to the direction in which it varies. Its self-advection vanishes.
[Column.coast](Column.lean) identifies its attained unforced
Navier–Stokes evolution. The amplitudes are multiplied by
$e^{-\tau}$ and $e^{-9\tau}$ with $\tau=\nu(\pi/2)^2\,\Delta t/h^2$.

Here the solver stores **momenta per unit density** in m²/s.
Multiply the station's two velocities by $h$ before using this interface.
Let $m$ be depth times mean velocity, $s$ depth times half the difference
between upper and lower velocities. [Water.local_coast](../Water.lean)
realizes the update on **every** pair $(m,s)$ by measuring that solution
again. In the browser it takes two exponentials and a matrix multiply.

$$
\begin{pmatrix}m'\\s'\end{pmatrix}
=
\begin{pmatrix}c+d&d\\d&c-d\end{pmatrix}
\begin{pmatrix}m\\s\end{pmatrix},
\quad c=\tfrac12(e^{-\tau}+e^{-9\tau}),\quad
d=\tfrac{\sqrt2}{4}(e^{-\tau}-e^{-9\tau}).
$$

For $\tau>0$, $d>0$. At a common initial mean, the next mean distinguishes
any two different contrasts (`Water.mean_detects`). This is an exact
statement for the column. Small differences may disappear in floating
point.

## Cross a face

The horizontal step uses a hydrostatic pressure. At a face, the two
half-depth averages of normal velocity are $(m+s)/h$ and $(m-s)/h$.
They determine the profile whose squared velocity carries normal
momentum. [Sweep.lean](Sweep.lean) supplies the wave speed, normal
flux and choice of donor for tangential momentum. [Stress.lean](Stress.lean)
supplies the two mean squares and the flux of the contrast.
The two sweeps use the same [conservative update](Touch.lean) for
depth and all four momentum components.

* `Sweep.layers` and `Stress.layers` recover the two separate layer
  fluxes from their sum and difference. `Sweep.momenta` treats the
  uniform-layer control. `tangent_eq` identifies each donor with
  the incoming water used by the [arrival test](Arrival.lean).
* `layers_positive` checks one cell with positive neighbouring depths.
  When both face speeds times $\Delta t/\Delta x$ are below one,
  both provisional layers retain positive depth. Each keeps a positive
  part of its old depth and receives nonnegative contributions from
  the neighbours. The browser uses a limit of 0.76 and checks the
  second sweep on the first sweep's output.
* `mirror` gives zero discharge in each reflected layer. Both walls
  use the interior pressure expression so a level surface at rest
  sees identical floating-point pressures on both sides.

These are properties of the discrete equations. The choice of
numerical diffusion and the approximation by two layers remain
part of the model. Run `node examples/freeboard/layers.mjs` to check
the emitted fluxes against two independently transported layers.

## What averaging loses

The [collision experiment](../freeboard/stress.md) holds the pressure
and the numerical speed at the two faces fixed. Only the normal
advective stress changes. In a column with velocity
$u(x)=a\cos x+b\cos(3x)$ the mean squares in the two halves are $Q+R$
and $Q-R$, where

$$
Q=(a^2+b^2)/2,\qquad R=(a^2+2ab-b^2/3)/\pi.
$$

[Stress.halves](Stress.lean) integrates the squared velocity of
`Column.profile`. `Stress.cost` gives the excess of $Q$ over
$(m/h)^2+(s/h)^2$ as the average of the two within-half variances.
The player passes $hQ$ and $hR$ to the mean and contrast fluxes.
`Stress.layers` shows this acts separately on the two half-column
stresses. The same slab momenta enter the numerical damping.
Interchange the two half averages. By `Stress.swap` the original
minus the swapped normal stress is $\pi^2(5-4\sqrt2)ms/(8h)$.
It vanishes exactly when $m$ or $s$ is zero (`Stress.swap_eq_iff`).
At a resting receiver [Face.complete](Face.lean) enumerates the four
possible pushes for two unsigned layer readings.

[Collision.opposite](Collision.lean) gives two preparations with opposite
first transfers at a common face speed. `Collision.indistinguishable`
keeps the two half averages of each neighbour, the velocity sum at
every depth and the combined mean square. Each separate column admits
an unforced periodic evolution by [Fifth.coast](Fifth.lean).
The transfer itself concerns Freeboard's horizontal sweep.

Two controls isolate the role of that sweep. At half the profile
change, `Collision.speed_gap` gives the precise difference in numerical
speeds needed to change the sign. With both speeds held fixed,
`Stress.refit` tracks a change in the middle column's stress alone.
Both neighbours receive a change while the middle's own total
momentum is unchanged at that stage.

## Two opposite columns

In §2.4 give two isolated columns the same fixed depth and opposite
profiles. Over one wait let the slow cosine retain fractions $p,q$
in the two columns. The fast one retains $p^9,q^9$. With identical
mixing the surface velocities cancel at every date.

With the worn glaze, $0<p<q<1$. For starting amplitudes $a,b$ in
the first column put $A=a(p-q)$ and $B=b(p^9-q^9)$. The sums of
the two surface velocities after one wait and after twice that wait are

$$
S_1=A+B,\qquad S_2=(p+q)A+(p^9+q^9)B.
$$

Subtract $(p^9+q^9)S_1$ from $S_2$. The coefficient left on $A$ is
positive, so this determines $A$, then $B$, then $a,b$.
[`Water.Surface.opposed_identifies`](Surface.lean) proves uniqueness.
The [experiment](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/scuff.mjs) uses the unrounded sums.
As the rates approach equality the divisions amplify measurement error.
In the live pool, depth and horizontal transport can change during the wait.

## What a bead samples

The hand and the hoop use the same blend of the two layers.
At the red bead take the components along the tangent to the
circle. The upper and lower velocities are $u=(m+s)/h$ and
$v=(m-s)/h$. The point reading `red.contact` in §2.2 is

$$
w=\frac{m+(\sqrt{2}-1)s}{h}=\frac{1}{\sqrt{2}}u+
\left(1-\frac{1}{\sqrt{2}}\right)v.
$$

The slow cosine fitted to these velocities has amplitude
$a=\pi(2+\sqrt{2})w/8$. The fast cosine can reverse
the sign at the surface. [`Water.contact_layers` and
`Water.slow_from_contact`](../Water.lean) give both identities
with arguments $m/h$ and $s/h$, the values saved in `red.m` and `red.s`.
The [hoop](../../site/freeboard/hoop.js) computes the blend in each
cell under the beads. The centre reading alone cannot give the torque.

## Reading the surface

The surface and the upper half can move in opposite directions.
The glints use the current at the surface. From the same momenta,
`Water.surface_eq` gives this component of the velocity.

$$
a+b = \frac{\pi}{2h}\big((\sqrt{2}-1)m + \sqrt{2}\,s\big).
$$

At a known mean, this signed measurement already determines the contrast
(`Water.surface_detects`). The picture uses samples of the surface
velocity to shade a mesh, so a glint only gives a cue to motion.

How far does a tip of a bright fleck move? In one column, put
$D(t)=(1-e^{-t})/t$ for $t\ne 0$ and $D(0)=1$. The surface can
reverse during a step. Over its duration $\Delta t$, the signed
displacement in the fitted column is

$$
\Delta t\,\big(aD(\tau)+bD(9\tau)\big).
$$

[Travel.integrated](Travel.lean) identifies the average with the
integral of the surface velocity of the attained periodic solution
over a unit interval of rescaled time. `Travel.moments` gives the same
answer from the two averaged moments. The [player](../../site/freeboard/traces.js)
samples the four surrounding columns at the start of each viscous step.
It interpolates their time-averaged surface momenta, divides by interpolated
depth and moves the tip. `Travel.sample` checks that this gives the same
reading as interpolating the averaged moments, even across a change in
mixing rate. Holding the horizontal sampling point fixed over that step
is an approximation. [Follow a tip](../freeboard/traces.mjs) to compare
the formula with direct quadrature.

There is a way to keep the speed fixed while editing the current.
Write $M$ and $S$ for the two horizontal vectors with components $m$ and
$s$. Reflect $S$ across the line of $M$, using $-S$ when $M=0$. At every
depth and time along the isolated coast, the velocity has the form
$(A M + B S)/h$ with common scalar coefficients (`Water.sample_linear`).
Reflection fixes $M$ and preserves the length of each such combination
(`Water.reflected_speed`). Applying this to the two horizontal components,
`Water.reflected_column` gives **equal speed at every depth throughout
the coast**. Whenever the edit changes the contrast, `Water.mean_detects`
distinguishes the mean velocity vectors at any positive time.

At zero mean, reversing either component negates it throughout its coast
(`Water.opposed_component`). The [flat pool experiment](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/direction.mjs)
uses this to compare circulation with a gradient at the same initial speed.

The [layer experiment](../freeboard/layers.mjs) compares that reflection
with a swap in the moving pool. The swap sends $S$ to $-S$ everywhere.
It preserves the sum of the two layers’ kinetic energies but can change
the speed of the reconstructed profile.

The fixed-depth calculation is one part of a
[free-surface approximation](../freeboard/README.md). The walls, horizontal
transport, forcing by the hand and overflow take the pool outside the
periodic problem. Nothing here assigns a Toromi lifetime reading to the pool.

## Take a recording back to the library

The [station](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/station.md) divides both momenta above by the
current depth. Write the resulting velocity pair as $p=(u,v)$. A recorded
change is a **difference of velocities** across a solver operation. It
acts on a different starting pair by addition. Local time runs during
mixing alone.

- [Reading.lean](Reading.lean) gives the fresh reading of the periodic
  column, the action spent on each coast and the size of any recorded kick.
- [Station.lean](Station.lean) gives the recording two interpretations.
  `Water.Station.play` is a matrix calculation. `extend` realizes the same
  steps as an `APulso.History`. Each coast attains its endpoint.
  `discounted` and `charge` connect the calculation to the library payoff.
- `common` removes all common increments when comparing final **velocities**.
  `reply` and `from_rest` separate the contributions when the recordings
  themselves change. A split of the input to a linear velocity calculation
  gives no such additive split of the nonlinear reading $G$.

The generated [reading module](../../site/freeboard/reading.js) comes from
`Water.reconstruct`, `APulso.Column.tailFormula` and
`Water.Station.contrastPrice`, together with [Touch.lean](Touch.lean).
The ordinary pool also uses the stroke, mass flux and depth updates from
`Water.Touch`. A [test stroke](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/touch.md) uses the sum of three
depth changes to estimate the contrast. `signal_error` bounds the effect
of numerical diffusion, `certificate` gives the error in the estimate and
`payoff_bound` prices it on every common program of the periodic shear.

## Which way does the top go?

[Surface.lean](Surface.lean) uses one signed velocity component. Write $m$
for the mean velocity and $s$ for the contrast, both **after** dividing
momenta by depth. With $U=m+s$ the upper average, the two cosines give

$$
V=\tfrac{\pi}{2}(\sqrt{2}\,U-m)
$$

at the surface. `Surface.sign` tests the sign of $s$ from intervals for
$m$ and $V$. By `return_iff`, both halves move forward on average and the
top moves back exactly when $0<U<m/\sqrt{2}$.

What fixes that conclusion? Add $q(3\cos 3x+5\cos 5x)$. Its integral
vanishes over each half, yet the top gains $8q$. Even fixing the integral
of squared speed leaves a choice. `example_pair` gives the following two
profiles in the same periodic shear geometry.

| Coefficients of $\cos x,\cos 3x,\cos 5x$ | Surface velocity |
|---|---:|
| $12,-17,0$ | $-5$ |
| $12,-8,15$ | $19$ |

The two layer averages agree and both are positive. The squared speeds
have equal integrals because the cosines are orthogonal over the depth
and $17^2=8^2+15^2$. These are instantaneous column comparisons. They
place a limit on what we can infer from Freeboard's two stored averages
without its choice of profile.

[Fifth.lean](Fifth.lean) follows these states into the unforced future.
`Fifth.detected` shows that every positive local time separates the
means when the perturbation is nonzero. The [earlier test](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/README.md#does-the-hidden-current-come-back)
keeps this extra mode on one experimental branch.

For the comparison in [§2.3](../../paper/A-PULSO.md#23-can-the-surface-turn-around-on-its-own)
take `Fifth.turns` and `Fifth.forward`. The first cosine now has
coefficient $1/2$ in both profiles. The last two coefficients are
$(-1,0)$ and $(-8/17,15/17)$. Theorems `Fifth.pair_initial` and
`Fifth.pair_layers` give the same two positive layer averages
and the same integral of squared speed. Follow the isolated
coasts with `Fifth.pair_readings` and `Fifth.pair_signs`.
The first surface crosses zero at local time $\log(2)/8$.
The second is at least $e^{-t}/34$ at every finite $t\ge 0$.

## Ask one running pool

[Two local preparations and a tagged spill](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/control.md)
use the same solver as the player. [Mirror.lean](Mirror.lean) gives an
exact criterion for a control and a bound for a mismatch. The hypothesis
in `SharedTicks` concerns the local update on each accepted tick.

[A current beside three stations](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/toys.md#how-long-can-a-cell-stay-still-beside-a-current)
can move a cell along one axis while the other component stays zero.
In [Arrival.lean](Arrival.lean), `one_face_iff` treats a resting cell
with one active face in the final sweep and no spill. If both layers
of its neighbour move transversely, both transverse momenta stay zero
after exchange and mixing exactly when neither layer flows in.

Ordinary play uses `refill` and `landing` from [Spill.lean](Spill.lean).
`refill_momenta` tracks each component of both layers. For depth
$h>0$ and loss $0\le\ell\le h/2$, the lower layer transfers a fraction
$\ell/h$ of its momentum to the upper layer. At a corner sum the
losses and outgoing momenta of both faces first. [The outlet test](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/outlet.mjs)
checks both components before mixing, including a corner at the cap.

For one face `after_spill` uses the packet's tangential velocity $v$.
The outgoing momentum along that wall is $\ell v$. At a corner
the other face also carries normal momentum in this direction,
so one packet's $v$ no longer suffices. Given the single-face
relation, `recover` carries it through the mixing step.
`certificate` propagates the measurement errors. The observer in
[spill.js](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/site/freeboard/spill.js) can discard both depths.
[Transit.lean](Transit.lean) proves `late_sign` for this smaller record.
The clocks of emission and arrival appear separately in the examples.

## How much did the four faces turn the water?

Use [Torque](Torque.lean) for the angular moment of the transverse
forces about any origin. An x face transfers y momentum, a y face
transfers x momentum. `faces` sums the two impulses per internal
face. `edge_defect` gives the residual for arithmetic averages on
square cells, and `corner_balance` proves cancellation when each
pair of crossing directions shares one value at a vertex. Add the
normal wall reactions separately.

[Remap](Remap.lean) tests a different demand. On four unit cells,
can arbitrary transverse fluxes cancel the internal turn while each
isolated pair spends at most its initial tangential kinetic energy?
`obstruction` gives a counterexample for every transfer duration
strictly between zero and one. This is a pairwise test, with no
assertion about the energy change of the entire water step.

[Unseen](Unseen.lean) gives two smooth preparations at unit depth.
They agree on cell means, first moments, pointwise kinetic energy,
cell stresses and normal velocities along each face. The horizontal
cut carries opposite signed transverse impulses per unit time.
`resolved` evaluates both by the same `Torque.faces` identity.
The angular moment represented at cell centres can change while
the total angular moment stays fixed.

## Which details can we discard?

[Stripes](Stripes.lean) proves the periodic transfer balance and the
alternating projection of the mean and slope rates. In the
[eight-row experiment](../../waterworks/STRIPES.md) two preparations
can agree on the parcel totals chosen for three readings and still
require opposite answers at a fourth. The sign difference persists
at tick 33.

[DepthProbe](DepthProbe.lean) proves that two modes hidden from all
four quarter averages give a nonzero contact velocity after damping.
A smooth contact with the same two half weights remains silent.
The [column trial](../../waterworks/DEPTH.md) independently advances
the slab averages and measures the effect of refitting them.

[Basin](Basin.lean) bounds gross departures through all four faces
of a slab. Under the joint speed bound, `budget` leaves at least
6/25 of the original depth before counting arrivals. The `remap`
theorem sums the shares of any payload over a covering partition.
The [sealed pool](../../waterworks/BASIN.md) uses this accounting
for both horizontal momenta and dye, then damps the depth modes.
Its [comparison](../../waterworks/basin_reference_test.ml) checks
two slabs against JavaScript and eight against the strip.

[Ordering](Ordering.lean) derives a threshold for a second donor
to cross the midpoint in [one step](../../waterworks/ORDERING.md).
[Labels](Labels.lean) follows two [labelled pieces](../../waterworks/LABELS.md)
through a second prescribed deformation. It distinguishes the
exact stored input from a real input known only up to rounding.
[Cube](Cube.lean) iterates those stretches from the exact tie.
Its threshold theorem decides which orders of interaction must
vanish in the [Boolean cube](../../waterworks/performance/CUBE.md).

[Pushes](Pushes.lean) matches the work and first contact of two
depth profiles. [Launch](Launch.lean) cancels the first discrete
mass imbalance of their horizontal kick, walls included.
[Exchange](Exchange.lean) checks a separate change in the
[live contest](../../waterworks/CONTEST.md). Swapping velocity
pairs within a half preserves the work of a common contact
increment there. Subsequent contacts may see different water.

## Reuse the formulas

[Water.lean](../Water.lean) defines the arithmetic once. For the proofs
the variables are real numbers. [EmitWater.lean](../EmitWater.lean)
substitutes JavaScript and OCaml expressions into the same definitions.
The printer, floating-point operations and surrounding time steppers
are outside the Lean proof.

The same command checks [torque.js](../../waterworks/torque.js)
and [torque.ml](../../waterworks/torque.ml). The [OCaml client](../../waterworks/torque_test.ml)
recounts impulses, changes the origin, checks every signed grid up to
3 × 3 and compares the energy calculation with a separate expansion.
It runs on its own with `cd waterworks && dune exec ./torque_test.exe`.
Use `Waterworks.Torque.Double` for floating-point calculations or supply
arithmetic to `Waterworks.Torque.Make`. Its `tangent_flux` takes twice
the layer discharge. The `cost` of moving water between two unit masses
takes the actual signed rate and requires positive final masses.

[Water.Damping](Damping.lean) follows [the column transform](../../waterworks/column.ml).
`orthogonal` isolates each retained odd mode. `components` checks that one
factor per mode serves both velocity components. `share` gives the converse
for arbitrary inputs at the same positive duration. Two columns with mixing
rates $r,s$ and depths $h,g>0$ have the same real damping operator exactly
when $r g^2=s h^2$. The [live checks](../../waterworks/performance/live.sh)
separately test the binary64 calculation within each column.

From the repository root, with Elan and Node 22.7 or later, the following
builds the proofs, checks the committed JavaScript against the output
and exercises the pool solver.

~~~sh
lake build Water
lake env lean -DwarningAsError=true --run examples/EmitWater.lean
node examples/freeboard/check.mjs
node examples/freeboard/layers.mjs
node examples/freeboard/hoop.mjs
node examples/freeboard/traces.mjs
node examples/freeboard/stress.mjs
~~~

After changing a formula, rebuild Water and append `--write` to the
second command to regenerate both modules. A new example can follow the same
pattern as `clock`. Write the scalar calculation, prove its interpretation
on real inputs and include the expression in `Emit.moduleText`. A proof
about the real inputs and an independent numerical test catch different
kinds of mistakes.
