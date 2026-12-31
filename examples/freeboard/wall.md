# How much of the wave gets out?

Open [the console workshop](https://protonk.github.io/a-pulso/freeboard/?toys).
Start the two [sealed waves](sealed.md) of §2.10 again, this time with a
weir 34 cm above still water at the right wall. The minus row is the default.

~~~js
const { openStrip } = freeboard.toys;
const minus = openStrip();
const plus = openStrip({ velocity: [1.56, 0.6, 1, -0.7, -0.9] });
const middle = minus.station(2.5);
console.table([minus.at(190), minus.at(916)]);
console.log(middle(916), middle(190));
console.log(1e6 * plus.at(240).volume, 1e6 * minus.at(240).volume);
~~~

The arguments to `at` are **sample numbers**. At 240 Hz, sample 190
is 19/24 s. Here are the two readings for the minus launch.

| Sample | Outward flux (m²/s) | Immediate drop (mm) | Local memory (mm) | Returned drop (mm) |
| ---: | ---: | ---: | ---: | ---: |
| 190 | 0.001367 | 0.4130 | 0.0111 | 0 |
| 916 | 0 | 0 | 0.0029 | 0.3590 |

Add the three drops to `height` to recover `sealed`, the rise in metres
at **this end** with both walls closed. At sample 916 the weir has
closed. A reflected disturbance from the earlier release now accounts
for most of the drop. By one second the plus launch has released
0 and the minus launch 188.22 mL per metre of outlet. The stored
`volume` is in m³ per metre, or m².

[The toy](../../site/freeboard/wall.js) computes one discharge history.
It evaluates elevation and depth-integrated flux at a station from the
launch and that history. Reuse the function returned by `station(x)`
to visit other samples at the same position. Setup takes quadratic
work in the number of samples for each path. A long run can pause the
browser. The toy leaves the ordinary pool running its own equations.

Use `height` and `velocity` as in `sealedStrip`. The launch elevation
is the amplitude $A$ at the left end. The sealed right elevation is
$-A$. Choose 1–256 odd depth modes, enough for the supplied velocities.
The default uses 64. Start at or below the crest on the right.
Use `step` in seconds from 10 ns to 0.1 s and `steps` from 1 to 8192
for a total of at most 24 s. By default there are 1200 steps in 5 s.

## One unknown at the right wall

Keep the linear interior of the sealed strip with $W=5$, $H=1.12$,
$g=9.81$, $r=0.09$ in SI units. Retain $n$ odd depth modes
$j=1,3,\ldots,2n-1$. Allow every horizontal frequency. For rise $\eta$,
speeds $U_j$ and rightward flux $Q$ use

$$
b_j=\frac{2\sin(j\pi/2)}{j\pi},\quad d_j=rj^2,\quad
Q=H\sum_j b_jU_j,\qquad
\eta_t=-Q_x,\quad (U_j)_t=-2g b_j\eta_x-d_j U_j.
$$

At $x=0$ keep $Q=0$. At $x=W$ impose the scalar law
$Q=q=\kappa[\eta-h]_+^{3/2}$, with $\kappa=\sqrt g(2/3)^{3/2}$
and crest $h\ge0$. Here $[v]_+=\max(v,0)$. With $w_j=2gHb_j^2$,
$c=\sqrt{\sum_j w_j}$, $a=1/c$, the right-going characteristic carries

$$
P=Q+c\eta,\qquad (\partial_t+c\partial_x)P=-H\sum_j b_jd_j U_j.
$$

Thus at fixed arrival $P$ the level is $(P-q)/c$ and the reflected
value $c\eta-Q$ is $P-2q$. Solve the increasing equation

$$
a q+(q/\kappa)^{2/3}=[P/c-h]_+.
$$

Equality at the crest gives zero discharge. At sample 190 substituting
$P/c$ alone gives `withoutPresent` about 0.001466 m²/s, 7% too much.
This comparison holds `incoming` fixed. [Water.Wall](../Water/Wall.lean)
proves the characteristic identity under regularity assumptions, the
unique scalar solve and the power and volume balances for local rates.
How do we find $P$ without advancing the entire interior?

## What comes back

Subtract the sealed motion with the same initial data. Denote the
resulting zero-initial-data fields by $\delta\eta,\delta Q$. For a
positive real Laplace variable $s$ put

$$
D(s)=\sum_j\frac{w_j}{s+d_j},\quad F(s)=sD(s),\quad
B(s)=1/\sqrt{F(s)}=a+\psi(s).
$$

For a regular solution admitting the transforms,
$\widehat{\delta Q}=-D\partial_x\widehat{\delta\eta}$ and
$\partial_{xx}\widehat{\delta\eta}=(sB)^2\widehat{\delta\eta}$.
The zero flux at the left selects a multiple of $\cosh(xsB)$.
Fixing the flux at the right gives

$$
-\widehat{\delta\eta}(x)=B\frac{\cosh(xsB)}{\sinh(WsB)}\widehat q,
\qquad
\widehat{\delta Q}(x)=\frac{\sinh(xsB)}{\sinh(WsB)}\widehat q.
$$

Expand the denominator as a geometric series. For each $m\ge0$ there
are two distances $\ell=(2m+1)W\mp x$. Both paths contribute
$B e^{-\ell sB}$ to the drop per unit release. The shorter path adds
$e^{-\ell sB}$ to the flux response and the longer subtracts it.
At the right wall the drop response is $Z=B\coth(WsB)$.

**Why the drop is positive.** Here is a real partial fraction argument
for any finite depth list above. Write

$$
B(s)=\frac{2}{\pi}\int_0^\infty\frac{du}{u^2+F(s)}.
$$

For fixed $u>0$, $F'(s)=\sum_j w_j d_j/(s+d_j)^2>0$ off the
poles. There is one root $-y$ of $F=-u^2$ between each successive
pair of poles and one between $-d_1$ and zero, by the endpoint
values. These exhaust the $n$ roots after clearing denominators.
The integrand has constant part $1/(u^2+c^2)$ and simple fractions
$1/(F'(-y)(s+y))$. Integrating the positive weights gives

$$
\psi(s)=\int\frac{\mu(dy)}{s+y},\qquad
M=\int\mu(dy)=\lim_{s\to\infty}s\psi(s)=\frac{\sum_j w_jd_j}{2c^3}.
$$

The mass follows by monotone convergence and expansion of $F$ at infinity.
Write $p=a\delta_0+\rho(t)\,dt$ with
$\rho(t)=\int e^{-yt}\mu(dy)$ on $t\ge0$. Then $\widehat p=B$.
The measure $\nu(dt)=\int y e^{-yt}\mu(dy)\,dt$ has mass $M$
and $s\psi(s)=M-\widehat\nu(s)$. Consequently the travel measure

$$
E_\ell=\delta_{a\ell} * e^{-\ell M}
\sum_{k\ge0}\frac{\ell^k}{k!}\nu^{*k}
$$

is a probability with transform $e^{-\ell sB}$. Here $*$ is time
convolution and the zeroth power is $\delta_0$. The wall measure
$K=p+2\sum_{m\ge1}p*E_{2mW}$ is positive. Only finitely many paths
can contribute by any given date. Its mass at zero gives `directDrop`
$a q$. The rest of $p$ gives `memoryDrop` and the sum gives `returnDrop`.
Thus $\eta(W)=-A-K*q$ and $P/c=-A-(K-a\delta_0)*q$.

The first return starts at `roundTrip` $2Wa$. Its mass at that exact
date, `front`, is $2a e^{-2WM}$. Adding depth modes increases
$\sum_j w_j d_j$ linearly while $c^2\le gH$ by the odd inverse-square
sum. At 256 modes `front` is only $3.4\times10^{-13}$ s/m. The
computed return still lowers the surface by over 0.4 mm at its peak.

## What a finite list misses

Test the transformed continuity equation against $\cos(m\pi x/W)$.
Integration by parts gives a boundary term $-(-1)^m\widehat q$.
The flux law gives the interior term $-D(m\pi/W)^2$ times the
elevation integral against that cosine. Evaluating the resulting
cosine expansion at $W$ cancels the alternating sign. Retaining the
constant and $L$ nonconstant horizontal modes gives

$$
Z_L(s)=\frac1{Ws}+\frac2W\sum_{m=1}^L\frac1{s+D(s)(m\pi/W)^2}.
$$

For fixed $s$ this recovers $Z$ as $L$ grows. The coefficients are
absolutely summable and the tail costs at most $2W/(\pi^2 D(s)L)$
for $L>0$. Yet as $s\to\infty$, each fixed list gives zero and
the full expression gives $a$. Both pass the low frequency test
$WsZ\to1$. [Water.WallCutoff](../Water/WallCutoff.lean) checks
these limits of the formulas. The inversion above is by hand.

**Measure the difference at first opening.** Start the clock when the
sealed right elevation crosses the crest. Let $S$ be its excess over
the crest, $S(t)/t\to\alpha>0$. Suppose there has been no earlier
release. Write the drop as $a_0q+J$, with $a_0=a$ for the full
response or zero for a fixed horizontal list. On the wet branch

$$
\frac{S-(q/\kappa)^{2/3}}q=a_0+J/q.
$$

Before the first return the remaining kernel has continuous density,
initially $p_0=M$ for the full response. Each finite horizontal term
is a strictly proper rational transform with leading term $1/s$
before normalization, so its inverse is continuous at zero with
value one. Thus the list starts at $p_0=(2L+1)/W$. Either density
is positive for sufficiently small times. Hence $0\le q\le\kappa[S]_+^{3/2}$
there and $J=O(t^{5/2})$. Substitution gives
$q\sim\kappa(\alpha t)^{3/2}$ and then
$J\sim(2/5)p_0\kappa\alpha^{3/2}t^{5/2}$ by integration.

The quotient therefore tends to $a_0$. Compare discharge with
$\kappa S^{3/2}$ at the actual sealed excess. By the mean value theorem
the difference is asymptotic to $(3/2)\kappa\sqrt{\alpha t}(a_0q+J)$,
quadratic in $t$ for the full response and cubic for a fixed list.
Replacing $S$ by its tangent can introduce an earlier curvature term.
[Water.WallOpening](../Water/WallOpening.lean) checks the implications
given the stated orders of $S$ and $J$.

The toy uses the recorded drops for `dropPerFlux` to avoid subtracting
nearly equal elevations. It returns `null` at zero discharge.
[The opening test](opening.mjs) also tries a reopening. An earlier
release can then make $J/q$ enormous.

## Count the water twice

Join the discharge samples by straight segments, with $q=0$ up to time
zero. The primitive $V$ starts at zero. Trapezoids integrate this
interpolant exactly. Can we recover $V(t)$ from the surface at date $t$?

For step $\Delta$ and generating variable $z$ put $s_\Delta=(1-z)/\Delta$.
Keep the physical travel time $a\ell$ separate. The [browser](../../site/freeboard/wall.js)
uses coefficients

$$
P_k(\ell)=[z^k]\exp(-\ell s_\Delta\psi(s_\Delta)),\qquad
G_{k+1}(\ell)=[z^k]\left(\psi(s_\Delta)\sum_{i\ge0}P_i(\ell)z^i\right),
\quad G_0=0.
$$

These are the `flow` and `memory` arrays, both indexed from $k=0$.
To obtain $B(s_\Delta)$ let $R=\sum_j (w_j/c^2)d_j/(s_\Delta+d_j)$.
Each summand expands geometrically. Starting at $z=0$, use
$B=a/\sqrt{1-R}$ and $2(1-R)B'=R'B$ to read successive coefficients.
Do the same for the exponential by differentiating it with respect to
$z$. This replaces integration over $\mu$ in the implementation.

At fixed $t$, set $t_k=t-a\ell-k\Delta$ and transport the **primitive**
as $T(\ell)=\sum_k P_k(\ell)V(t_k)$. Differentiating the generating
function in $\ell$ gives $P_k'=(G_k-G_{k+1})/\Delta$. This supplies
the coefficient hypothesis of [Water.WallVolume](../Water/WallVolume.lean).
Take enough terms that the next date is at or before launch.
By `transport_deriv`, the drop along this path is

$$
-T'(\ell)=\sum_k\left(
a P_k(\ell)q(t_k)+G_{k+1}(\ell)
\frac{V(t_k)-V(t_k-\Delta)}{\Delta}\right).
$$

The flux uses $\sum_k P_k(\ell)q(t_k)$ with the path's sign.
Integrate the two drops over $0\le x\le W$. The distances for
pair $m$ cover $[2mW,2(m+1)W]$ once, so we get
$T(2mW)-T(2(m+1)W)$. The drops are continuous since $q(0)=0$.
Sum to a distance with $a\ell\ge t$, where $T$ vanishes.
What remains is $T(0)=V(t)$ because $P_0(0)=1$ and the other
coefficients there vanish. This is the telescoping in `volume`.

**The three weights.** Write $a\ell/\Delta=m+f$ with $0\le f<1$.
At sample $i$ read $q(t_k)$ with weights $1-f,f$ starting at index
$i-m-k$ and going backwards. Integrating the same interpolant
over the previous step gives three weights for the mean,

$$
\frac{(1-f)^2}{2},\quad
1-\frac{(1-f)^2+f^2}{2},\quad
\frac{f^2}{2}.
$$

Even at $f=0$ the mean takes only half of the newest sample.
All allowed steps are shorter than a round trip. Thus at the outlet
the current coefficient is $a+\psi(1/\Delta)/2$. Let $e_i$ be the
sealed excess above the crest less the drop from strictly older samples.
Use bisection to solve
$(a+\psi(1/\Delta)/2)q_i+(q_i/\kappa)^{2/3}=[e_i]_+$.
The reported `incoming` already accounts for the current half of
local memory.

Volume agreement holds in exact arithmetic for this construction.
The surface is still an approximation. For example, before interpolation,
`gridFront` uses $2a\exp(-2W\psi(1/\Delta)/\Delta)$.
At 64 modes and 240 Hz this gives 0.01990 s/m where `front` gives
0.00051 s/m. [The one-mode comparison](telegraph.mjs) evaluates an
independent time-domain solution through the first return. It also
integrates the actual station drops in space, splitting at every
change of interpolation interval.

## Stability on a fixed horizon

Let $k=K-a\delta_0$. The continuous equation is $q=\Phi(S-k*q)$
where $\Phi$ solves $a q+(q/\kappa)^{2/3}=[u]_+$ for input $u$.
This inverse is $c$-Lipschitz. For $s\ge2$ per second,

$$
c\widehat k(s)\le cB(s)-1+\frac{c}{Ws}
\le \frac{\pi}{\sqrt8}\sqrt{1+r/s}-1+\frac{\sqrt{gH}}{Ws}
<0.467.
$$

Use $\coth v\le1+1/v$, retain just the first term in $D$ for
an upper bound on $B$, and use $c\le\sqrt{gH}$. The last inequality
uses the strip constants. In the norm $\sup_t e^{-4t}|q(t)|$
the fixed point map therefore contracts, by positivity of $k$.
On a finite interval it preserves continuous histories starting
at zero when $S(0)\le0$. This gives a unique continuous discharge
for a given continuous sealed trace.

For the grid, leave the half-step memory in the remainder when
estimating the contraction. Consider a path lag $x=a\ell+u$ in
the measure $k$. Replacing $s$ by $s_\Delta$ in $e^{-su}$ gives
the probabilities of a Poisson variable $N$ of mean $u/\Delta$
as coefficients. Thus the grid weights read the release at lag

$$
Y=\Delta\left(N+\operatorname{Round}((a\ell+v)/\Delta)\right).
$$

Here $v=0$ for the direct part of each return and $v$ is uniform
on $[0,\Delta]$ for memory, giving the mean above. Round goes
up with probability equal to the fractional part and down otherwise.
Take the draws independently given $v$. The code sums the weights
deterministically. With $s'=(1-e^{-4\Delta})/\Delta\ge2$ for
$0<\Delta\le0.1$, we have $\mathbb E e^{-4Y}\le e^{-s' x}$.
Indeed the Poisson factor is $e^{-s'u}$ and rounding a fractional
part $f$ contributes $1-f\Delta s'\le e^{-f\Delta s'}$.
This gives the same contraction bound at grid dates.

For fixed depth count, $Y\to x$ in probability as the step shrinks,
since $\operatorname{Var}(\Delta N)=u\Delta$. The continuous solution
extended by zero to negative dates is uniformly continuous through
any fixed $T$. Its expected change under this shift tends to zero
uniformly through $T$ for each lag. Only $x\le T$ or $Y\le T$
contribute, so twice its maximum times $e^{4T-2x}$ dominates the
error and is integrable against $k$. Dominated convergence gives
consistency. Dividing the resulting fixed point defect by $1-0.467$
bounds the weighted solution error. This describes refinement of
the mathematical rule, without the browser's size limits or rounding.

**A different sign test.** Apply `weights()` to signed disturbances.
Six alternating unit samples a round trip apart give +0.248 for
the sum of discharge times drop in [one trial](wall.mjs). Keep
only lags shorter than two trips and it becomes −0.880. See
[the signed work test](signed-work.md) for the complete history.

## Did we miss a spill?

The outlet law holds at grid dates. Between them the linear interpolant
uses the next solved sample. Try raising the rim a little.

~~~js
for (const hz of [60, 240, 960]) {
  const run = openStrip({ rim: 0.34903, step: 1 / hz, steps: hz });
  const rows = Array.from({ length: hz + 1 }, (_, i) => run.at(i));
  console.log(hz, rows.filter((row) => row.q > 0).length, 1e6 * run.at(hz).volume);
}
~~~

We count 0, 3 and 12 wet samples in the first second. A dry sample
leaves the interval between readings undecided. For the continuous
model a positive discharge requires a strict sealed excess at the
**right** wall by positivity of $K$. Conversely, if the sealed right
level strictly exceeds the crest by a given time, some release must
have occurred by then. Zero release throughout would reproduce the
sealed level. The sealed strip's `firstRim` tests both ends and includes
equality.

**An independent volume bound.** For the original minus launch and
34 cm rim, [wall-volume.py](wall-volume.py) gives strictly between
188.07 and 188.34 mL per metre for the continuous equation, for every
finite $n\ge64$ with all added speeds initially zero.

1. Enclose the 64-mode sealed motion with a degree-16 Taylor polynomial
   at 2048 steps per second. Accumulate local errors in the contracting
   energy norm. An acceleration bound controls interpolation. Apply
   [the longer-list bounds](../Water/StripSpeed.lean) to both the
   elevation and the remaining energy. By 1.25 s the energy excludes
   all later crossings. Only the interval $(691/1024,465/512)$ s
   can contribute, before the first reflection.
2. For $m(t)=r\sum_j e^{-rj^2t}/\sum_j j^{-2}$, expand
   $B=a(1-\widehat m)^{-1/2}$ to get
   $\rho=a(m/2+3m*m/8+\cdots)$. Bound below with the first 64 terms
   of $m$ and an upper bound on its denominator. For the upper bound
   compare the Gaussian sum with its integral. The resulting envelope
   $b/\sqrt t+d$ has mass below one on a quarter second. Its convolution
   square is bounded there by $\pi(b+d/2)^2$, so further terms are
   bounded by a geometric series.
3. On each cell enclose the past drop using the oldest and youngest
   possible ages, including a full cell for the current upper bound.
   Apply the monotone inverse $\Phi$ to the resulting linear excess
   bounds. Integrate using $\int_0^u\Phi(y)\,dy=2u q/5+a q^2/10$ for
   $u\ge0$, $q=\Phi(u)$, by substitution of the inverse law.
   Directed integer and rational calculations give the stated interval.

This bound concerns the scalar wall equation. It supplies no error
certificate for a browser run or law for momentum removed from a
moving upper layer in the ordinary pool.

~~~sh
node examples/freeboard/wall.mjs
node examples/freeboard/opening.mjs
node examples/freeboard/telegraph.mjs
node examples/freeboard/signed-work.mjs
python3 examples/freeboard/wall-volume.py
~~~
