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

Here the signed means are +0.5 and −0.5 m/s. This accounts for the
factor of one half on the speed gap. The two stored moments cannot
retain the fifth cosine. A two-moment refit of either preparation
therefore gives the second row.

## Keep more of the initial current

The [strip](../../site/freeboard/strip.js) takes exact slab averages of
each prescribed profile, then transports the slabs separately. After
each sweep the slabs have different thicknesses. Refill equal layers
by overlap with the transported layers, carrying each donor's velocity.
On $n$ equal layers use the first $n$ odd cosines for the viscous
step. Averaging a cosine on each slab multiplies its midpoint samples
by a common factor for that mode. The factor cancels between the
two cosine transforms. The strip retains all $n$ averages for the
next sweep. Its ends stay out of reach during the twelve steps.

With the same speed of 6 m/s on every face, the first momentum is

| Slabs | Two fitted cosines | Opposite changes |
|---:|---:|---:|
| 2 | 0 | 0 |
| 4 | −0.006445 | +0.005684 |
| 16 | −0.008904 | +0.004633 |
| 64 | −0.009065 | +0.004564 |
| 128 | −0.009073 | +0.004560 |

The grid is finer only in depth. This tests what follows from the
**chosen** initial profile. It cannot select a profile from the two
averages. The strip checks the speed bound, water balance and momentum
balance before mixing. In the two-layer control with local speeds,
it reproduces the full pool at the probe for all twelve steps, both
for constant halves and for the refit.

## When the numerical speed decides

Let each face choose its own speed from the fastest slab on either
side plus that side's gravity wave speed. Also try **half** the change
above. It still preserves both half averages and the velocity sum at
every depth. The combined mean square now falls by $17q^2/2$.

| First momentum, 128 slabs (m²/s) | Common speed | Local speeds |
|---|---:|---:|
| Fitted | −0.009073 | −0.007814 |
| Half change | −0.002257 | +0.004821 |
| Full change | +0.004560 | +0.016748 |

The local speed gap alone reverses the middle row. For the exact
profile integrals, [Collision.speed_gap](../Water/Collision.lean)
places the threshold at $\pi^2(191\sqrt2-259)/1088$ m/s. The finite
strip measures the speed gap and checks the two directions separately.

Split each original block along $y$ into 1, 4, 16 or 64 cells. Use
64 slabs and shorten the step by the same factor. `stress.widths()`
disables mixing for this transport comparison. Read the average
momentum in the original middle block at $1/240$ s.

| Cells per block | Fitted, common / local | Half change, common / local | Full change, common / local |
|---:|---:|---:|---:|
| 1 | −0.00907 / −0.00781 | −0.00225 / +0.00482 | +0.00456 / +0.01673 |
| 4 | −0.00692 / −0.00675 | −0.00122 / +0.00044 | +0.00466 / +0.00758 |
| 16 | −0.00698 / −0.00708 | −0.00050 / −0.00034 | +0.00639 / +0.00680 |
| 64 | −0.00738 / −0.00749 | +0.00007 / +0.00004 | +0.00806 / +0.00811 |

The endpoint signs persist here. The half change has no settled
direction in this test. None of these tables gives a continuum limit.

## When does the middle turn?

Restore mixing and the original horizontal grid. Start from the fitted
preparation. Compare moving two layers with fitted stresses, moving 64
slabs and refitting their two moments after every wait, and keeping all
64 slab velocities. The second and third calculations transport the
same number of slabs. The middle column starts out moving negatively in
all three. `stress.turns()` records the first positive sample after
mixing, in units of $1/240$ s.

| Speed (m/s) | Two layers with fit | 64 refitted | 64 kept |
|---|---:|---:|---:|
| 6 | 7 | 7 | 9 |
| 9 | 6 | 7 | 7 |
| Local | 7 | 8 | 10 |

These are sampling dates. With half the step, the last row becomes
7.5, 8 and 10. The date depends on the transport, the profile retained,
the damping rule and the clock. In particular the two signs at step
seven can be readings of turns occurring at different times.

## One refit

Keep 128 slabs and the common speed of 6 m/s. After one full step
replace **only the middle** by the fitted cosines with the same two
half averages. Retain 128 slabs thereafter. This intervention keeps
the depth and both layer momenta. It can change the mean square.

In `stress.once()` let $\delta$ be the change in depth times mean
square. The next transport changes each of the two adjacent momentum
fluxes by $\delta/2$. The fluxes cancel at the middle and enter its
neighbours with opposite signs. [Stress.refit](../Water/Stress.lean)
gives this identity with each face speed held fixed through the edit.

For `stress.once('reflected')` exchange the starting columns and
reverse every velocity. Run the untouched and edited strips again.
Each entry below is edited minus untouched in m²/s, rounded to eight
decimal places. The last column is a later reading of the middle.

| Preparation | Left | Middle | Right | Middle after mixing |
|---|---:|---:|---:|---:|
| Original | −0.00004689 | 0 | +0.00004689 | +0.00001109 |
| Reflected | −0.00004689 | 0 | +0.00004689 | −0.00001109 |

The changes after transport are $(-d,0,d)$ with
$d=\Delta t\,\delta/(2\Delta y)$. Reflection exchanges the outside
entries and reverses their signs, leaving the triple unchanged.
Weighting by position and summing over cell widths gives
$2(\Delta y)^2 d$ in either case. The middle's vertical distribution
already differs from the untouched one. Mixing acts within the
column, so the later difference requires no return from a neighbour.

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
in these trials. The volumes are sensitive to the tick and remain
unconverged. The existing speed limit controls the layer depths.
We have no stability or accuracy guarantee for the modified momentum
equation. Horizontal diffusion, projection onto two layers, the hand
and the outlet all affect this comparison. The ordinary player keeps
its existing transport rule.
