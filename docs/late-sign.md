# How late can a sign change?

Start a **global unforced coast** at time zero. Fix one real linear
measurement of norm at most one on a unit Fourier mode of a mean-zero
flow on the torus, with viscosity one. Call its signed reading $S(t)$.
Write $C(t)=e^tS(t)$ and $L=\lim C(t)$. When $L=0$, [neither sign test](which-way.md) will ever fire.

| What is fixed first? | What can happen with $L=0$? |
| --- | --- |
| One release, one nontrivial reading | After any positive delay there are only finitely many zeros. Eventually the sign is strict. |
| A budget and dates $T,2T,\ldots,mT$ | One can choose a release giving **any** signs at those exact dates. |
| A budget and one horizontal sine wind, even before $m$ is known | In any $m$ prescribed open windows we can select dates, then realize every sign list by varying only the initial vertical profile. |

The [exact-date result](exact-dates.md) now fixes both the wind and
all the dates. It also fixes a common response scale for every target
in the unit cube on that schedule.

These constructions use the same meter throughout, the pairing of
vertical velocity with $\sin x$. Each experiment coasts without
further kicks. What makes this possible is that $L=0$ imposes at most
one linear condition when the horizontal velocity is fixed.
The remaining vertical data can carry many independent readings.
We have to allow their magnitudes to shrink. Taking longer finite
lists gives no infinite sequence of reversals on a single release.

**Proof status.** The constructions and the energy estimates below
are checked for Toromi flows. The fixed-coast conclusion uses classical
Navier–Stokes analysis. Lean checks the argument from its scalar
hypotheses, including the complex change of time. Deriving the full
expansion and analytic continuation for Toromi's solution remains
outside the kernel.

## What pays for a reversal?

Let $E(t)=\|u(t)\|_2^2$ in normalized volume, $F(t)=\|\nabla u(t)\|_2^2$,
and $D(t)=e^{2t}E(t)$. The energy identity gives
$D'=-2e^{2t}(F-E)\le0$. For any two attained times $0\le s\le t$,

$$
\boxed{\quad e^{2s}(C(s)-C(t))^2
       \le 2D(s)\bigl(D(s)-D(t)\bigr).\quad}
$$

Here is why the **drop** appears. Write $S'=-S+N$. A pair of nonzero
integer frequencies $p,q$ feeding the observed mode has $|p+q|^2=1$.
If both had squared length one, $|p+q|^2$ would be even. At least one
input has squared length at least two, so its squared amplitude can be
charged to $F-E$. Apply $2ab\le a^2+b^2$ to the two factors in the
convolution, putting a free multiplier $\delta>0$ on the other input.
Summing gives

$$
\delta |N|\le \delta^2 E+(F-E).
$$

For $v\ge s$ this makes both functions

$$
\pm 2\delta e^s C(v)+D(v)+2\delta^2 e^{s-v}D(v)
$$

nonincreasing. Drop the last nonnegative term at $v=t$ and optimize
over $\delta$. This proves the boxed inequality
([`feedback_excess` and `center_variation`](../APulso/SecondRate.lean)).
Since $D$ decreases to a finite limit, taking $t\to\infty$ and then
$s\to\infty$ proves, without any expansion,

$$
S(s)=Le^{-s}+o(e^{-2s}).
$$

A change of sign between samples makes the left side of the box at
least $(e^{2s}S(s))^2$. Thus if the signs alternate at
$t_0<\dots<t_n$, then

$$
\sum_{i=0}^{n-1}(e^{2t_i} S(t_i))^2
\le 2D(t_0)\bigl(D(t_0)-D(t_n)\bigr).
$$

In particular if the first $n$ magnitudes clear $\eta e^{-2t_i}$
with $\eta>0$, then $n\eta^2\le 2D(t_0)^2$. A lower bound $G\ge e^{-B}$
and $t_0>0$ let us replace $D(t_0)$ by
$2B/(1-e^{-2t_0})$ on the right. See
[`turn_cost`, `turn_sum` and `turn_count`](../APulso/TurnCost.lean).
This limits detectable reversals. It leaves room for infinitely many
tiny ones in an abstract scalar trace.

## Why one fixed reading settles

For a global regular solution, the Foiaș–Saut expansion projected
onto the reading gives real polynomials $P_j$ with, for each $N$,

$$
S(t)=\sum_{j=1}^N P_j(t)e^{-jt}+o(e^{-Nt}).
$$

See [Hoang and Martinez, Theorem 1.1](https://arxiv.org/pdf/1511.03523#page=4).
The spatial period is $2\pi$ and the mean is zero. A fixed Fourier
measurement is continuous already in $L^2$. Each finite truncation
suffices for its own estimate. Convergence of the infinite series is
irrelevant.

A first nonzero polynomial gives $S(t)\sim c t^d e^{-nt}$, with
$c\ne0$ and, by the energy estimate when $L=0$, **$n\ge3$**.
The sign is then the sign of $c$. The dangerous case is cancellation
of every polynomial. Even real analyticity on $(0,\infty)$ would
allow $e^{-t^2}\sin t$ at this point.

[Foiaș, Hoang and Nicolaenko](https://londmathsoc.onlinelibrary.wiley.com/doi/10.1112/plms/pdl003)
encountered this difficulty for helicity. Their complex-time result
for the velocity applies here too. The velocity is analytic at
positive times and has a bounded holomorphic continuation on a region
containing

$$
t_0+\{\tau+i\sigma:\ \tau>0,\quad
       |\sigma|<\sqrt{2}\,\tau e^{\alpha\tau}\}
$$

for some $t_0,\alpha>0$. See
[Foiaș, Hoang and Saut, Section 3.4, p. 744](https://www.jaac-online.com/data/article/jaac/preview/pdf/20180306.pdf#page=18).
Extend the **real** measurement complex-linearly on the complexified
space of real fields. For instance, continue the pairing with $\sin x$
using the difference of the two opposite Fourier coefficients divided
by $2i$, with the order chosen to give $-\operatorname{Im}\widehat u_z(1,0,0)$
on real fields. Taking an imaginary part *after* continuing time would
break holomorphy.

The [logarithmic shift](../APulso/LateDomain.lean)

$$
z\longmapsto t_0+2+\pi/\alpha+z+\alpha^{-1}\log(1+z)
$$

takes the closed right half-plane into that region. On the real
half-line it advances time and covers a tail. If every $P_j$ vanishes,
the pullback is bounded, holomorphic inside, and smaller along the real
ray than every exponential decay rate. The Phragmén–Lindelöf uniqueness
theorem in Mathlib makes it zero. Analyticity then gives zero at
every positive time and continuity includes release. A nontrivial
reading therefore has a leading term. Its zeros on any remaining
compact positive interval are isolated and finite.

[`late_sign_of_zero_amplitude`](../APulso/LateSign.lean) makes the
three analytic inputs explicit. No claim about accumulation of zeros
at the release instant follows from positive-time analyticity.

## Why every finite list can still occur

Use a horizontal shear $f(y,t)e_x$ and vertical velocity
$2\operatorname{Re}(e^{ix}\sum_j z_j(t)e^{ijy})e_z$.
The shear evolves by heat. It transports the vertical velocity and
receives no feedback from it. With this wind fixed, the entire
vertical evolution, $S(t)=-\operatorname{Im}z_0(t)$, $C(t)$ and $L$
are [linear in the initial vertical profile](../APulso/LateLinear.lean).

A list of $m$ dates and $L=0$ asks for $m+1$ linear conditions.
We can shrink the fitted vertical data by one positive factor after
solving. This keeps $L=0$ exactly and preserves all signs. With any
$B>0$, [`Late.Record`](../APulso/LateRelease.lean) requires

$$
3W_{-1}(u(0))<B,\qquad G(u(0))>e^{-B},\qquad S(0)=L=0,
\qquad C(t_i)=c\,y_i\quad(c>0).
$$

The first bound prices a single kick from rest. The second guarantees
a global coast and bounds its action. Neither gives a lower bound on $c$.

### Keep one wind for all lengths and windows

Choose $f(y,t)=-2r e^{-t}\sin y$ with $r>0$ small enough for the
budget. Allow only sine profiles with odd transverse frequencies in
the initial vertical data. Their rows are imaginary and satisfy
$z_{-j}=(-1)^jz_j$. Both properties persist under

$$
z_j'=-(1+j^2)z_j+r e^{-t}(z_{j-1}-z_{j+1}).
$$

**One open interval of exact readings identifies this entire profile.**
Take a difference. If $S$ is zero throughout the interval, then
$z_0=0$. Its equation gives $z_{-1}=z_1$, while the symmetry gives
$z_{-1}=-z_1$. Both vanish. The equation at each successive zero row
then gives the next zero row. See [`Current.window`](../APulso/CurrentWindow.lean)
and [`Late.identify`](../APulso/SineWindow.lean).

Why does this reach back to the initial rows? For a current with
heat rates $a+j^2$ and summable wind of mass $M$, suppose every row
is zero at time $H$. Fix a positive integer $J$ and weight the rows
on $[0,H]$ by $e^{\lambda t}$ with $\lambda=a+J^2+J$. The weighted
supremum $K$ over rows and times is finite. Each rate is at least $J$
away from $\lambda$. Estimate the low rows backwards from the zero
endpoint and the high rows forwards from their bounded initial data.
With $I=\sup_j|z_j(0)|$ this gives

$$
K\le I+MK/J,\qquad |z_j(0)|\le MK/J\quad (|j|\le J).
$$

For $J>2M$, $K\le2I$ independently of $J$. Send $J$ to infinity.
[`Current.backwards`](../APulso/CurrentReturn.lean) needs no smallness
or finite support assumption. The window argument uses the sine
wind and the symmetry to get the whole zero endpoint in the first place.

Now use just the first $m+1$ odd sines. After imposing $L=0$ and
fewer than $m$ sample constraints there is a nonzero direction
preserving them all. The next open window must detect that direction
somewhere. Choose that date. A multiple of this direction can now fit
any new target without changing previous values. Repeat. The
[linear argument](../APulso/LateWindows.lean) chooses the dates
**before** the targets. [`Late.one_wind`](../APulso/LateOneWind.lean)
works even inside arbitrarily short, arbitrarily late windows.

### Keep exact dates

For any $T>0$ take $n=m+1$ and use the initial fields

$$
u_x=-2r\sum_{p=1}^{n}p\sin(py),\qquad
u_z=-4r\cos x\sum_{p=1}^{n}p b_p\sin(py).
$$

Here $r$ can depend on $T$ and $m$. For the $p$th basis experiment
($b_p=1$, all others zero), let

$$
R_p(t)=\frac{L_p-C_p(t)}{r^2}.
$$

The [uniform first-interaction estimate](../APulso/LateColumn.lean)
gives $R_p(t)=e^{-2p^2 t}+O_n(r)$ for all $t\ge0$.
The two factors of transverse heat decay come from the wind and the
cargo. Measuring the remaining change subtracts the common initial
overlap. At $t=0$ we get $R_p(0)=L_p/r^2$.

The matrix of these measurements at $0,T,\ldots,mT$ tends to a
transposed Vandermonde matrix with distinct nodes $e^{-2p^2T}$.
[Invertibility persists](../APulso/LateTones.lean) for small $r$.
Solve with the **actual** matrix, using a zero first target for the
amplitude and negative subsequent targets for the desired $C$ values.
[`Late.clock` and `Late.reversal`](../APulso/LateClock.lean) give the
full list and the two-date case. The nodes bunch near zero as $T$
increases, so this argument supplies no uniform accuracy guarantee.

### Check a three-tone example

In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/late_sign.py`. With $T=k\log 2$ set
$q=2^{-k}$, $r=q^{10}/65536$, $h=q^6/2$, and take

$$
(b_1,b_2,b_3)=\left(h,-1,\frac{L_2-hL_1}{L_3}\right).
$$

For three tones the wind's unscaled Fourier mass is $12$ and the
$p$th vertical profile has mass $2p$. The error bound on $R_p$ is
$4r\cdot12^2\cdot 2p$. Apply it at zero to enclose $b_3$, then at
$T,2T$ to bound the two signs over that whole enclosure.
[The script](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/late_sign.py) checks rational inequalities
for five delays. Each horizontal pair costs $2r$ in $W_{-1}$ and
each vertical group costs at most $4r|b_p|$. At $k=10$ the bounds give $S(T)>2^{-324}$ and
$S(2T)<-2^{-355}$. This is a bound for a release defined using the
true $L_p$. The script never computes them or rounds $b_3$ to a
nominal value. The bounds are sufficient, with no claim of optimality.
An approximate setting can spoil the cancellation. A small nonzero
$L$ eventually wins over all faster-decaying contributions.

After `lake build` inspect the results with

```sh
lake env lean --stdin <<'EOF'
import APulso
open APulso APulso.Slice
#check SlowMode.center_variation
#check SlowMode.turn_count
#check SlowMode.second_remainder
#print LateSign.Expansion
#print LateSign.ComplexTail
#check LateSign.ComplexTail.halfPlane
#check SlowMode.late_sign_of_zero_amplitude
#check Current.backwards
#check Late.identify
#print Late.Record
#check Late.one_wind
#check Late.clock
#check Late.reversal
#print axioms Late.one_wind
#print axioms Late.reversal
EOF
```

## Can we fix both the wind and the dates?

Yes. For the small single sine wind, $L,C(t_1),\ldots,C(t_m)$ are
linearly independent on the first $m+1$ odd sine profiles for **every**
$0<t_1<\cdots<t_m$. The [proof by counting zeros](exact-dates.md)
uses the gap estimate above at each finite row. It also shows which
families of schedules share one positive response scale.
