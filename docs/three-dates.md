# Three dates for the same rows

By [§1.42](../paper/A-PULSO.md#142-where-can-the-ace-play)
a failure to join would make many rows give together.
Each received earlier. Did they ever receive together?

For common intervals on every miss, see [the two tallies](two-tallies.md).
For [counts and durations](receipts.md), assume the scaled squared
slope stays bounded.

Here are two conditional calculations by hand. A positive gap
forces the score of §1.42.6 to exceed its limit on most late
dates. Add the upper bound asked about in §1.41.18, even along a
subsequence, and we can find an interval of receipt and an
interval of giving for the same rows. They stay occupied all
the way between.

The question at the end of §1.42 is wider. On **any** failure
to join, even with zero gap,
[the finite list in (154)](../APulso/CutWitness.lean) and
[the simultaneous rates in (155)](../APulso/CutRightWitness.lean)
use one $\alpha>0$ independent of the start and the deletion
allowance. For any fixed start and any $L>0$ there are arbitrarily
late $t$ with one finite list that works after any deletion of
at most $L/\sqrt{T-t}$ rows. It works for every later attained
date and for the right derivative at $t$.
Which rows contribute can depend on the later date.
The intervals below use extra hypotheses and their own choice
of dates and rows.

## How far above the limit?

Take one motion on $[s,T)$ giving an arc on every closed prefix,
with projected force $g$ continuous in $H^5$ through $T$. As in
[§1.39](../paper/A-PULSO.md#139-what-can-we-do-with-a-limiting-velocity),
write
$$
 x_p=|u_p|,\quad e_p=x_p^2,\quad E=\sum_p e_p\le M,\quad
 Y=\sum_p |p|^2 e_p,\quad \int_s^T Y<\infty .
$$
Each row tends to $a_p$, and $E$ tends to $E_*$. Assume
$$
                    D=E_*-\sum_p |a_p|^2>0 .
$$
This is conditional throughout. We have no example of such a gap.

Write $w_p$ for the nonlinear work rate and $W_p(x,y)$ for its
integral from $x$ to $y$. Recall
$$
 d_p(t)=-W_p(t,T),\quad \ell_p(t)=[d_p(t)]_+,\quad
 A(t)=\sum_p[-d_p(t)]_+,\quad \sum_p d_p(t)=D .
$$
Use $e_p(T)=|a_p|^2$. The four tests at one row give
$$
 \begin{aligned}
 P_p(r,t,b)&=\big[\min\{W_p(r,t),-W_p(t,b),\\
 &\hspace{72pt}e_p(t)-e_p(r),e_p(t)-e_p(b)\}\big]_+,\\
 P_r(t,b)&=\sum_p P_p(r,t,b).
 \end{aligned}
$$

**Fix $s\le r<T$ and $J>0$.** Except on a set of measure $o(h)$
in $(T-h,T)$ as $h\downarrow0$,
$$
                 P_r(t,T)>D+J h^{1/3}.
$$

Indeed, start the cuts of
[§1.41](../paper/A-PULSO.md#141-can-we-start-again-at-every-cut)
at $t$ itself. Write $C_n(t)=\sum_{|p|<n}d_p(t)$ and
$B_t=Y(t)+\int_t^T\|g\|_0^2$. At every integer $n\ge1$,
(135) gives $C_{2n}(t)\ge D-B_t/(4n^2)$. By (142) and (144),
with $K=12(1+2M)$,
$$
 A(t)\ge C_n(t)-D
 \ge \frac{D-B_t/(4n^2)}{K\sqrt n}-\frac{B_t}{n^2}.
$$
Choose $n=\lceil c(1+B_t)^{2/3}\rceil$. Then
$B_t/n^2\le c^{-2}(1+B_t)^{-1/3}$ and
$n\le(c+1)(1+B_t)^{2/3}$. Taking $c$ large enough gives
$A(t)\gtrsim(1+B_t)^{-1/3}$. Thus $A^{-3}$ is integrable.
Here $A$ is measurable by summing continuous row readings.

By (150), $P_r(t,T)\ge D+A(t)-K_r(T-t)$. For small enough $h$
a failure of the strict inequality requires
$A(t)\le(J+1)h^{1/3}$. Those dates have measure at most
$$
             (J+1)^3 h\int_{T-h}^T A(t)^{-3}\,dt=o(h).
$$
For each successful $r,t$ we can keep the strict inequality on
a finite list, then close at any sufficiently late attained
$b<T$ by continuity at those rows. By (146) the extra score
$\Delta_r(t)$ also exceeds the displayed threshold.

## Two intervals

Now suppose in addition that for one fixed $s\le r<T$, one
constant $A_0$ and an unbounded set of positive integers $R$,
$$
                     C_R(r)-D\le A_0/\sqrt R .
$$
Write $\delta=R^{-5/2}$. All constants below can depend on the
motion, $r$ and $A_0$. They are uniform for all sufficiently
large $R$ in that set.

**Claim.** There are two closed intervals $I_-<t<I_+$ and
at least $cR^3$ rows $q$ with $R\le |q|<BR$, for fixed
$c>0$ and $B>1$. Both intervals have length comparable to
$\delta$. Their distances from $t$ and from $T$ are comparable
to $\delta$ too. For every one of these rows,

* $x_q\asymp R^{-3/2}$ throughout the span of both intervals,
  including the time between them.
* On $I_-$ both $w_q$ and $e'_q$ are at least $cR^{-1/2}$.
  On $I_+$ both are at most $-cR^{-1/2}$.
* For every $y\in I_-$ and $z\in I_+$ we have
  $P_q(y,t,z)\ge cR^{-3}$.

We will also find many input pairs at each such row.

## Find the middle date

Put $E_{\ge m}=\sum_{|p|\ge m}e_p$. Use (142) just at $R$.
For **every** $L\ge1$ we then have
$$
 \int_r^T E_{\ge LR}
 \le \frac{1}{(LR)^2}\int_r^T Y_{\ge R}
 \lesssim L^{-2}\delta .
$$
Two estimates locate the losses at a date $z$. For $m\ge1$,
$$
 \begin{aligned}
 \sum_{|p|<m}\ell_p(z)&\lesssim (T-z)m^{5/2},\\
 \sum_{|p|\ge m}\ell_p(z)&\le E_{\ge m}(z)
                              +m^{-2}\int_z^T\|g\|_0^2 .
 \end{aligned}
$$
For the first use $|w_p|\le2M|p|x_p$ and Cauchy–Schwarz over
$O(m^3)$ rows. For the second use (137) with weight $m^2$
on just the positive losses beyond the cut.

Take $0<\varepsilon<D/12$. Choose three dates in order.

* For large fixed $H$, averaging gives a date $\alpha$ with
  $H\delta\le T-\alpha\le2H\delta$ and
  $E_{\ge R}(\alpha)\le\varepsilon$. The losses above or at
  $R$ total at most $2\varepsilon$.
* Choose $0<b<H/2$ small enough that $b\delta\le T-t\le2b\delta$
  puts the losses below $R$ at most $\varepsilon$.
  Choose $B$ large enough to find $t$ there with
  $E_{\ge BR}(t)\le\varepsilon$ by averaging again.
  The losses at or above $BR$ total at most $2\varepsilon$.
* Choose $\beta=T-\sigma\delta$ with $0<\sigma<b$ small enough to put
  the losses below $BR$ at most $\varepsilon$.

All three dates are attained for large $R$. On $R\le|q|<BR$
we obtain
$$
 \sum_{R\le |q|<BR}\min\big([W_q(\alpha,t)]_+,[-W_q(t,\beta)]_+\big)
                        \ge D-6\varepsilon .
$$
Indeed $W_q(y,z)=d_q(z)-d_q(y)$, so each minimum is at least
$\ell_q(t)-\ell_q(\alpha)-\ell_q(\beta)$. The losses at $t$
over all rows total $D+A(t)$. It matters that the second
integral begins at the actual end of the first.

## Follow each square

Omit outputs with $x_q(t)>N R^{-3/2}$. There are at most
$MR^3/N^2$ of them. By Cauchy–Schwarz their total absolute
work over $[\alpha,\beta]$ costs at most
$O(\delta R\sqrt{MR^3/N^2})=O(1/N)$. Fix $N$ large enough
to keep at least half the lower bound.

By (107), $|p|x_p$ is bounded uniformly. Write $N_p$ for the
nonlinear term in the row equation. Since $|N_p|\le M|p|$,
$$
        |\dot u_p|\le |p|^2 x_p+M|p|+|g_p|\lesssim |p|
        \qquad(p\ne0).
$$
Thus $x_q=O(R^{-3/2})$ on the entire interval for each
remaining output. Consequently
$$
            |w_q|\lesssim R^{-1/2},\qquad
            e'_q=w_q+O(R^{-1})
$$
by the bounds on $|q|^2 e_q$ and $x_q|g_q|$.

The sum of the minima is bounded below by a positive constant,
each term is $O(R^{-3})$ and there are $O(R^3)$ terms. Discard
those below a sufficiently small multiple of $R^{-3}$. At least
a fixed multiple of $R^3$ terms remain. Integrating $e'_q-w_q$
costs $O(R^{-7/2})$ per row, so on every one of these rows
$$
       e_q(t)\ge\max(e_q(\alpha),e_q(\beta))+d,\qquad
       d=c_0 R^{-3}
$$
for a fixed $c_0>0$.

Before $t$ take the **last** passage through $e_q(t)-3d/4$,
then the **first** passage from there to $e_q(t)-d/2$.
After $t$ do the same going backwards. Between the two lower
passages $e_q$ stays at least $d/4$. During each passage from
one level to the other it stays at least $d/2$ below $e_q(t)$.

On the earlier passage there is a set of dates of measure
$\gtrsim\delta$ with both $e'_q$ and $w_q$ at least a fixed
positive multiple of $R^{-1/2}$. Indeed the rise is $d/4$
in time $O(\delta)$. Slopes below a small multiple of
$R^{-1/2}$ account for at most half this rise, and all slopes
are $O(R^{-1/2})$ in absolute value. Use the bound on $e'_q-w_q$
to keep both signs. On the later passage we get the same
conclusion for $-e'_q$ and $-w_q$.

## Make the dates common

From both sets for every row remove short strips around
$\alpha,t,\beta$ of width a small fixed multiple of $\delta$.
Also remove dates with $E_{\ge LR}>\eta^2$. Take $\eta>0$ small
compared with the work margins, then fix $L>B$ so large that
the measure bound $O(L^{-2}\eta^{-2}\delta)$ for these dates
still leaves $\gtrsim\delta$ in each set.

Take the Cartesian product of each row's two remaining sets.
The sum of their areas is $\gtrsim R^3\delta^2$ in a rectangle
of area $O(\delta^2)$. Thus **one pair of dates** serves at
least a fixed multiple of $R^3$ of the same rows. Keep those
rows and call the dates $z_-,z_+$.

At either date $z$, vary the date by at most $\kappa\delta$.
The part of $u$ below $LR$ changes by $O_L(\kappa)$ in
$\ell^2$, by the derivative bound on $O_L(R^3)$ rows. Its
squared norm therefore changes by $O_L(\kappa)$. As $E\to E_*$,
the part at or above $LR$ keeps squared norm at most
$\eta^2+O_L(\kappa)+o(1)$. Taking $\kappa$ small after $L$,
the full change of $u$ in $\ell^2$ is $O(\eta)$. By Cauchy–Schwarz
on the two terms of the convolution difference,
$$
 |N_q(y)-N_q(z)|\le 2|q|\sqrt M\,\|u(y)-u(z)\|_0 .
$$
The output itself changes by $O(\kappa R^{-3/2})$. Thus for
small enough $\eta,\kappa$ we keep both rate margins, reduced
by at most half, throughout the two intervals.

Since $|e'_q|\lesssim R^{-1/2}$, shortening both intervals
by a fixed factor if necessary keeps $e_q\ge d/8$ across
their span and $e_q\le e_q(t)-d/4$ on them. Integrate
$e'_q-w_q$ once more to obtain the claimed lower bound on
$P_q(y,t,z)$ for every choice of the outside dates.
The maxima can occur at different dates.

## Which other rows are there?

For each retained $q$ use $w_q=\sum_p J_{pq}$ from §1.41.1.
Group the two input orders by adding $J_{pq}$ and $J_{q-p,q}$,
counting the diagonal once. On **each** interval there are
$\gtrsim R^3$ such unordered pairs per output whose combined
work rate throughout that interval has the indicated sign and
magnitude $\gtrsim R^{-7/2}$. Both inputs have lengths comparable
to $R$ and magnitudes comparable to $R^{-3/2}$. We allow one
last common shortening of the intervals.

Indeed, at $z_-$ or $z_+$ we have
$$
                |J_{pq}|\le 2|q|x_q x_p x_{q-p}.
$$
The first two factors $2|q|x_q$ cost $O(R^{-1/2})$.
In $\sum_p x_p x_{q-p}$ remove pairs with either input at or
above $LR$. This costs at most $2\eta\sqrt M$ by Cauchy–Schwarz.
We took $\eta$ small enough to preserve the work margin.

Below $LR$, the row derivative bound up to the trace gives
$x_p\le |a_p|+O_L(R^{-3/2})$. The set
$U=\{p\mid |a_p|>R^{-3/2}\}$ has size $o(R^3)$, by taking a fixed
finite part of $a$ with arbitrarily small $\ell^2$ tail.
Removing pairs with either input in $U$ costs at most
$$
 O_L\left(
 \sum_p |a_p||a_{q-p}|
 +R^{-3/2}\sqrt{\#U}\,\|a\|_0+R^{-3}\#U
 \right)=o(1).
$$
For the first sum use Cauchy–Schwarz and the fact that one
index has length at least $R/2$. Now removing either length
below $\theta R$ costs $O_L(\theta^3)$ by counting. Fix
$\theta>0$ small enough.

This leaves $O_L(R^3)$ pairs of size $O_L(R^{-7/2})$ in
combined work rate, with signed total still bounded away
from zero in units of $R^{-1/2}$. As before, counting gives
the required number with the required sign and margin.
That margin forces both input magnitudes $\gtrsim R^{-3/2}$.
On intervals of radius $\kappa'\delta$ all three coefficients
change by $O_L(\kappa' R^{-3/2})$. By trilinearity the combined
rate changes by $O_L(\kappa'R^{-7/2})$, proving persistence
for a single sufficiently small $\kappa'>0$.

We kept the same output rows on both intervals. The two lists
of input pairs at a row can differ. Must appreciably many of
these rows use some of the **same pairs** at both signs?
The counts alone leave room for disjoint lists.
