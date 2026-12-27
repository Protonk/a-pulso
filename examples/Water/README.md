# Two uses of a calculation from Lean

A browser can draw a motion whose path we know. It can also use a motion
we know to take one step inside a larger calculation.

Both pages import [motion.js](../../site/motion.js). Lean runs when we
prepare that file. The browser evaluates ordinary JavaScript.

## Draw a path

[Two threads](https://protonk.github.io/a-pulso/) starts with a line of
particles on a periodic box. The push changes the horizontal position of
particle $r$ to $r + d(t)\cos r$. The film uses two functions.

- `lift(t)` supplies $P(t)$ on the open interval $(0,1)$. The player sets
  it to zero at the ends and outside the interval.
- `drift(t)` supplies $d(t)$ after the push. It evaluates
  $4(1-\exp(1/2-t))$ with `expm1` to retain precision just after $t=1/2$.

[Water.height and Water.tracks](../Water.lean) identify these expressions
with [the material paths](../../APulso/ThreadLabels.lean). The
[player](../../site/threads.js) needs one more input for blue. A
[numerical solve](../two_threads/build.py) follows the extra vertical
motion along the moving labels and stores heights and speeds for playback.
The proof of the [marked velocities](../../APulso/ThreadMarkers.lean)
does not use the table.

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

The surface and the upper half can move in opposite directions.
The glints use the current at the surface. From the same momenta,
`Water.surface_eq` gives this component of the velocity.

$$
a+b = \frac{\pi}{2h}\big((\sqrt{2}-1)m + \sqrt{2}\,s\big).
$$

At a known mean, this signed measurement already determines the contrast
(`Water.surface_detects`). The picture uses samples of the surface
velocity to shade a mesh, so a glint only gives a cue to motion.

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
(`Water.opposed_component`). The [flat pool experiment](../freeboard/direction.mjs)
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

The [station](../freeboard/station.md) divides both momenta above by the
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

The optional [reading module](../../site/freeboard/reading.js) comes from
`Water.reconstruct`, `APulso.Column.tailFormula` and
`Water.Station.contrastPrice`, together with [Touch.lean](Touch.lean).
The ordinary pool also uses the stroke, mass flux and depth updates from
`Water.Touch`. A [test stroke](../freeboard/touch.md) uses the sum of three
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
means when the perturbation is nonzero. The [live test](../freeboard/README.md#does-the-hidden-current-come-back)
keeps this extra mode on one experimental branch.

## Ask one running pool

[Two local preparations and a tagged spill](../freeboard/control.md)
use the same solver as the player. [Mirror.lean](Mirror.lean) gives an
exact criterion for a control and a bound for a mismatch. The hypothesis
in `SharedTicks` concerns the local update on each accepted tick.

Ordinary play uses `refill` and `landing` from [Spill.lean](Spill.lean).
`after_spill` relates the surviving layer contrast to the departing
water. `recover` carries that relation through the mixing step.
`certificate` propagates the measurement errors. The observer in
[spill.js](../../site/freeboard/spill.js) can discard both depths.
[Transit.lean](Transit.lean) proves `late_sign` for this smaller record.
The clocks of emission and arrival appear separately in the examples.

## Reuse the formulas

[Water.lean](../Water.lean) defines the arithmetic once. For the proofs
the variables are real numbers. [EmitWater.lean](../EmitWater.lean)
substitutes JavaScript expressions into those same definitions. This small
printer, the floating-point operations and the surrounding time steppers
are outside the Lean proof.

From the repository root, with Elan and Node 22.7 or later, the following
builds the proofs, checks the committed JavaScript against the output
and exercises both consumers.

~~~sh
lake build Water
lake env lean -DwarningAsError=true --run examples/EmitWater.lean
node examples/two_threads/playback.mjs
node examples/freeboard/layers.mjs
node examples/freeboard/station.mjs
node examples/freeboard/touch.mjs
node examples/freeboard/paired.mjs
node examples/freeboard/spill.mjs
node examples/freeboard/fifth.mjs
~~~

After changing a formula, rebuild Water and append `--write` to the
second command to regenerate both modules. A new example can follow the same
pattern as `drift`. Write the scalar calculation, prove its interpretation
on real inputs and include the expression in `Emit.moduleText`. A proof
about the real inputs and an independent numerical test catch different
kinds of mistakes.
