# Which way does the middle move?

Run `node examples/freeboard/stress.mjs` or open the
[console experiment](toys.md#what-crosses-the-face). Read along
the positive $y$ direction. At rest depth 1.12 m put these currents
in three adjacent rows, repeated across the width of the calculation.

| Layer velocity (m/s) | Left | Middle | Right |
|---|---:|---:|---:|
| Upper | 1 | 0 | 0 |
| Lower | 0 | 0 | −1 |

Look at the middle immediately after the first transport. In the
ordinary pool the two contributions to its mean momentum balance.
Its *contrast* has changed. By the end of the first viscous step,
its mean momentum is positive.

## Two ways to average

Freeboard fits $a\cos x+b\cos(3x)$ to the two half averages, measuring
$x$ from the surface to the bed on $[0,\pi/2]$. It uses that profile
for mixing. For normal transport it squares each half average.
The [private branch](../../site/freeboard/stress.js) averages the square
of the profile in each half instead. The difference in each is exactly
the within-half variance. Both calculations use Freeboard's two sweeps,
speed rule, pressure, tangential donors and vertical exchange.

With the fitted stresses, the middle receives negative momentum.
Could the initial measurements have told us that? Write $b_L,b_R$
for the signed third cosine coefficients. Add
$q(3\cos(3x)+5\cos(5x))$ on the left and subtract the same function
on the right, with $q=3(b_R-b_L)/34$. The table of velocities above
is unchanged. So are the sum of the velocities at every depth and
the sum of the two column mean squares. The direction reverses.

| Preparation | Left mean square | Right mean square | First momentum (m²/s) |
|---|---:|---:|---:|
| Two constant halves | 0.500000 | 0.500000 | 0 |
| Two fitted cosines | 0.568472 | 0.771063 | −0.009076 |
| Opposite changes | 0.720650 | 0.618885 | +0.004559 |

These are [real arithmetic predictions](../Water/README.md#what-averaging-loses)
at equal face speeds, rounded for display. For depth $h$, step
$\Delta t=1/240$ s, width $\Delta y=10/192$ m, mean squares $L,R$
and numerical speeds $u,v$, the update is

$$
\frac{h\Delta t}{2\Delta y}
\left(L-R+\frac{u-v}{2}\right).
$$

The velocity sum in each column fixes its mean. The numerical term
uses the unit incoming layer speeds of this example. The two stored
moments cannot retain the fifth cosine. A two-moment refit of either
preparation therefore gives the second row.

## Keep more of the initial current

The [strip](../../site/freeboard/strip.js) takes exact slab averages of
each prescribed profile, then transports the slabs separately. After
each sweep the slabs have different thicknesses. Refill equal layers
by overlap with the transported layers, carrying each donor's velocity.
On $n$ equal layers use the first $n$ odd cosines for the viscous
step. Averaging a cosine on each slab multiplies its midpoint samples
by a common factor for that mode. The factor cancels between the
two cosine transforms. The strip retains all $n$ averages for the
next sweep. Its ends stay out of reach during the eight steps.

With the same speed of 6 m/s on every face, the first momentum is

| Slabs | Two fitted cosines | Opposite changes |
|---:|---:|---:|
| 2 | 0 | 0 |
| 4 | −0.006445 | +0.005684 |
| 16 | −0.008904 | +0.004633 |
| 64 | −0.009065 | +0.004564 |
| 128 | −0.009073 | +0.004560 |

Here refinement asks what follows from the **chosen** initial profile.
It cannot select a profile from the two averages. With local face
speeds, the 128-layer answers are −0.007814 and +0.016748. The change
comes from the speed term above. In both versions the strip checks
the speed bound, water balance and momentum balance before mixing.

The first answer has a short reach. Keep the fitted preparation and
the common speed. After seven steps, including mixing, the strip that
refits two moments has positive middle momentum. The 32-, 64- and
128-layer strips still have negative middle momentum. This discrepancy
also occurs with local speeds. In the two-layer control with local speeds
the strip reproduces the full pool at the probe for all eight steps,
both for constant halves and for the refit.

## Return to the pool

Repeat the [return stroke](README.md) with each transport rule.
The gesture is the same. The current affects how hard the hand pushes.
At 1.35 s delay the litres lost by 3.5 s are

| Tick | Player | Fitted stresses |
|---|---:|---:|
| 1/120 s | 7.591 | 8.618 |
| 1/240 s | 2.918 | 3.507 |
| 1/480 s | 1.605 | 2.017 |

At 1/120 s both controls at 0.75 and 1.75 s stay dry. Water balances
in these trials. The existing speed limit controls the layer depths.
We have no stability or accuracy guarantee for the modified momentum
equation. Horizontal diffusion, projection onto two layers, the hand
and the outlet all affect this comparison. The ordinary player keeps
its existing transport rule.
