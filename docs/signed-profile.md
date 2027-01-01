# Can a fixed kick miss the whole profile?

Take the two wave orientations of §1.7.4 of the [paper](../paper/A-PULSO.pdf),
with the same kick in both.
Allow the prescribed vertical velocity amplitude $a$ to change sign
between the push $s$ and release $H$. Can the transverse replay give
back exactly the horizontal shear at $H$ with $a$ nonzero in between?

**What is checked.** [`Thread.terminal_tests`](../APulso/TracerPair.lean)
identifies three equivalent observations on an attained transverse replay.
All the $(1,m,0)$ vertical coefficients vanish, every tracer on the
transported diagonal has zero vertical speed, or the fresh reading equals
that of the horizontal shear. Each says exactly that the whole terminal
velocity is the shear. The heights can still remember the journey.
For a profile nonnegative on $[s,H]$, positive somewhere on $[s,H)$
and zero at $H$, a kick of four and
$19(H-s)^2<8$, [`Nine.four_center`](../APulso/ThreadSeparation.lean)
rules out this return by a single negative coefficient.

[`Erase.two_pulses`](../APulso/EraseReturn.lean) now answers the
fixed-kick question affirmatively. Use a kick of four at zero, allow
the profile to change sign, and fix a sufficiently late release.
Both orientations then pass all three tests for the shear (the
row and diagonal tests apply directly in blue). Label zero has
opposite signed heights in the two replays. Their difference can
be prescribed after choosing the release date.

**What is experimental.** A construction suggested by Opus
runs the row equations backwards in the **row index**.
The finite calculation below can be reproduced. The infinite construction
at the end takes another route to the same row equations.

## Run the test

From the [lab checkout](../paper/README.md#older-calculations) run

```sh
uv run --script examples/signed-profile.py
```

The [experiment](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/signed-profile.py) constructs a different
signed profile at each depth $N$ for a kick of four and $H-s=1/2$. It
then replays that profile forward with Fourier cutoffs 20 and 24.
The table gives the largest absolute excess coefficient over the sampled
run and at release. The last column changes only the kick.

| Depth | During, kick 4 | At release, kick 4 | At release, kick 3.9 |
|---|---:|---:|---:|
| 3 | 0.0261 | $3.36\,10^{-7}$ | $4.97\,10^{-7}$ |
| 5 | 0.0188 | $9.74\,10^{-12}$ | $3.50\,10^{-9}$ |
| 7 | 0.0147 | about $10^{-16}$ | $3.35\,10^{-11}$ |

The kick $-4$ gives the same magnitudes as $4$. At the last depth
roundoff is comparable to the residual. Neither a small residual nor
increasing the depth with changing inputs establishes exact erasure
for one fixed input. Asking for exact return at every kick accumulating
at zero would run into [identification by the whole terminal field](coast-record.md).

## Which equations are being inverted?

Use elapsed time $x=t-s$, $L=H-s$, $q=\varepsilon e^{-x}$ and
$D=d/dx$. Here $a$ is the velocity amplitude. The drive is $a'+a$.
Write the **total** vertical coefficient at $(1,m,0)$ as
$(-i)^m e^{-x}Y_m$, with $Y_{-m}=(-1)^mY_m$. For $m\ge1$,
$$
 Y'_m=-m^2Y_m+(q/2)(Y_{m-1}-Y_{m+1}),\qquad
 Y'_0=-qY_1+e^x(a'+a)/2 .
$$
Put $Y_m=(q/2)^m m U_m/(m!)^2$ for $m\ge1$. Dividing by the
coefficient of $U_{m-1}$ gives, for $m\ge2$,
$$
 U_{m-1}=(1+\alpha_m D)U_m+\kappa_m e^{-2x}U_{m+1},
 \qquad \alpha_m=\frac1{m(m-1)},\quad
 \kappa_m=\frac{\varepsilon^2}{4m^2(m^2-1)}.
$$
Rows one and zero now determine the required background, starting at rest,
$$
 Y_0=U'_1+q^2U_2/8,\qquad
 a(x)=2e^{-x}\left(Y_0(x)+\int_0^x q^2 U_1/2\right).
$$
The integral must vanish at $L$ to give a compactly supported input.

## A finite check using polynomials

Set $U_{N+1}=0$ and $U_N=\beta$. A step using $\kappa_m$ descends
two rows and contributes one factor $e^{-2x}$. Hence the integrand
in the last display is a sum of $e^{-2kx}$ times constant-coefficient
derivatives of $\beta$, with $1\le k\le J=\lceil N/2\rceil$.
For a test that can impose all these moments algebraically choose
$$
 \beta=\prod_{k=1}^J(D-2k)\,[x(L-x)]^{N+J+3}.
$$
For each moment, integration by parts moves the corresponding factor
onto the exponential and kills the integral. The endpoint zeros absorb
all the derivatives. The script verifies the polynomial primitives
and endpoint conditions over the rationals before the floating-point
solve. This closes the system through row $N$. In the full system a
nonzero $Y_N$ feeds row $N+1$. The forward solve allows this leakage.

## Descent without a last row

Steps §1.9.19 through §1.9.24 of the [paper](../paper/A-PULSO.pdf) prove the
infinite descent directly. Keep one translated seed and start with
a copy in every rescaled row. Form the next correction at row $j$
by summing the derivative and double-step terms from all higher
rows of the preceding correction. Weighted derivative bounds make
each correction cost at most half as much as its predecessor.
Subtracting two neighboring sums gives the local equation.

The [series](../APulso/EraseSeries.lean) works for any seed with the
stated bounds. The [explicit bump](../APulso/EraseBump.lean) and
[positive moments](../APulso/EraseMoment.lean) make the result
nonzero at every depth. This uses intervals of length one and
leaves the release date free. The finite test above uses a different
input on a shorter interval.

## Two pulses that close the wave

Use the clock of §1.9.19, with $p=e^{-t}$. A pulse in $(d,d+1)$
silences every vertical row of the transverse replay. The original
wave still has amplitude $2p(t)J_d$ after the pulse, with
$J_d=8\int_d^{d+1}p^2U_1>0$. This is the boundary condition left
over from row zero. The [moment bounds](../APulso/EraseMoment.lean)
make $J_d$ of order $e^{-2d}$.

For the parallel replay take $A_d$ to be the integral of the drive.
Once the original wave is closed, this gives the final height of
label zero. In the transverse replay take $B_d$ to be the integrated
vertical speed along $x=4(1-p(t)),y=0$. The main term in both
measurements is proportional to $\int_d^{d+1}pY_0$, which is
positive and of order $e^{-d}$. In blue the horizontal position
introduces a factor $\cos 4<0$. All the higher rows together and the
error in using the limiting position contribute only $O(e^{-2d})$.
See [the estimates](../APulso/EraseSignal.lean).

Use the late drive multiplied by $J_0$ minus the early one multiplied
by $J_d$. The residual vanishes exactly. The contribution of the early
pulse to either height is only $O(e^{-2d})$, so the opposite signs
survive for large $d$. One common positive multiplier then sets the
separation. The [final theorem](../APulso/EraseReturn.lean) follows
the particles from the origin through the entire coast.

This gives no cutoff time for the half-unit experiment above. The
construction also uses a profile tailored to the kick of four. Varying
the amplitude of that kick while holding the profile fixed is a
different identification problem.
