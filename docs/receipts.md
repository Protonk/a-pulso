# Did the same rows receive together?

At the end of [§1.42.17](../paper/A-PULSO.md#14217-how-much-of-the-hand-must-stay-together)
we have a list of rows that give together. Each received earlier.
Can the receipts be spread out in time so that few ever overlap?

Here is a conditional answer for the paper's mean-zero periodic
equation with projected force continuous in $H^5$ through $T$.
Suppose a run on $[s,T)$ fails to join.
Write $\rho(y)=\sqrt{T-y}$, $x_p=|u_p|$, $e_p=x_p^2$ and
$Y=\sum_p |p|^2 e_p$. **Assume also** that $\rho Y\le M$ near $T$.
For each fixed $s\le r<T$ we can find arbitrarily late $t$ and a set
of at least $c\rho^{-3}$ of the very rows counted in (155), where
$\rho=\rho(t)$. All have $c/\rho\le |p|\le C/\rho$. On a common
interval before $t$ each receives nonlinear work and grows. On a
second interval starting at $t$ each gives and shrinks. Both intervals
have length $d\rho^2$ and lie within the last $C\rho^2$ units of time.
All four rates have magnitude at least $c\rho^2$. Constants are
positive and independent of $t$. Count both conjugate keys.

The idea of tracking a quarter of each climb comes from the note
*Did they receive together?* Lean checks the bounds (5) and (6)
by the route below, the common interval argument with
its quantitative inputs and the [zero-gap conclusion](../APulso/CutGap.lean).
The annulus selection and the estimate for changes in the rates
are still by hand. On every miss Lean checks both the [giving
test](tally.md) and a [two-column test](two-tallies.md) with common
intervals for arbitrarily many classes, with no upper bound on $\rho Y$.

## A short look back

Use $w_p$ for the nonlinear work rate and $f_p$ for the work rate
of the prescribed force. Write $B_p$ for the nonlinear term in the
velocity equation. Then
$$
 w_p=2\operatorname{Re}\langle u_p,B_p\rangle,\qquad
 e'_p=-2|p|^2e_p+w_p+f_p.
$$
For a finite set $A$ above frequency $R\ge1$,
[high_work_sq](../APulso/CutTailEnergy.lean) gives
$$
 R\left(\sum_{p\in A}|w_p|\right)^2\le1248Y^3.
$$
Pair the slope with the [convolution estimate](../APulso/SupplyConvolution.lean)
by Cauchy–Schwarz. This takes the absolute value at each output.

Increase $M$ once on an initial closed interval. To bound the energy
of $A$ at $y<T$, start at $z=\max(s,y-R^{-2})$. If $z=s$ the
initial cost is at most $Y(s)/R^2$. Otherwise $\rho(z)\ge1/R$
so the cost is at most $M/R$. Drop the negative heat term. The
total forcing work costs $O(R^{-2})$ by bounded energy and bounded
force. The nonlinear work costs at most
$$
 \frac{\sqrt{1248}M^{3/2}}{\sqrt R}
       \int_z^y (T-q)^{-3/4}\,dq\ \lesssim\ R^{-1}
$$
by [the fourth-root estimate](../APulso/CutTailClock.lean).
This proves `energy_tail_of_slope`, uniformly for all finite $A$.

Turn that around to [count the low modes](../APulso/CutLowEnergy.lean).
For $k=|p|\ge1$ we have $k^2\le4\sum_{1\le j\le k}j$. Sum first
over $j$ and use the tail bound $C/j$ at each integer $j$.
The result is $\sum_{|p|\le R}|p|^2e_p\le4CR$. Pair this with
the [lattice bound](../APulso/BrocotLattice.lean)
$\sum_{0<|p|\le R}|p|^{-2}\le26R$. Taking suprema of finite sums
gives, uniformly before $T$,
$$
 \sum_{|p|\ge R}x_p^2\lesssim R^{-1},\qquad
 \sum_{|p|\le R}x_p\lesssim R.
$$
Both hold for $0<R<1$ too, by zero mean.

## How much can one row contribute?

On a closed prefix ending at $b<T$ let $A_b$ be the supremum of
$k^2x_p$ for nonzero keys and all dates on the prefix. Continuity
in $H^3$ makes it finite. For any $\varepsilon>0$ split the
[convolution for $B_p$](../APulso/CutRowConvolution.lean) according
to the shorter input. The longer one has length at least $k/2$.

* If the shorter length is at most $\varepsilon k$, the other amplitude
  is at most $4A_b/k^2$. The smaller keys cost $O(\varepsilon k)$
  in the sum of amplitudes.
* For two larger keys, Cauchy–Schwarz and the two squared tails
  cost $O(1/(\varepsilon k))$.

The divergence costs $k$ and projection has norm at most one.
Thus $|B_p|\le 8C\varepsilon A_b+C/\varepsilon$. Fix $\varepsilon$
to make this at most $A_b/2+H$. Let $G$ bound the force amplitudes
and $S$ bound the initial $k^2x_p$. At any level of $k^2x_p$ above
$A_b/2+H+G$ the heat term makes the energy derivative negative.
[Comparison with a constant](../APulso/CutRowBound.lean) gives
$A_b\le\max(S,A_b/2+H+G)$, hence $A_b\le\max(S,2(H+G))$.
The bound is independent of $b$. With $g$ continuous in $H^5$
through $T$, [the row equation](../APulso/CutRowRates.lean) now gives
$$
 x_p\lesssim k^{-2},\quad |B_p|+|u'_p|\lesssim1,\quad
 |w_p|+|e'_p|\lesssim k^{-2},\quad |f_p|\lesssim k^{-7}.
$$

One consequence already holds at the original observation date.
[In Lean](../APulso/CutMatchedBounds.lean), the same list still
earns at least half the threshold in (155) after deleting any
set of at most $\delta\rho^{-3}$ keys for a fixed $\delta>0$. The keys
below $\eta/\rho$ cost at most $26C\eta/\rho$ together. Above that
cutoff each deletion costs at most $C\rho^2/\eta^2$. Choose $\eta$
first and then $\delta$.

## Keep the names

Use the actual [finite list from (155)](../APulso/CutRightWitness.lean)
with no erasures. Take any sufficiently late such $t$. The sum of
the matched rates on that list is at least $\kappa/\rho$.
Below $\eta/\rho$ the row bound costs $O(\eta/\rho)$.
Above $K/\rho$ the high work estimate costs $O(K^{-1/2}/\rho)$.
Fix $\eta$ small and $K$ large to retain half the sum.

The annulus has $O(\rho^{-3})$ keys. Discard rates below
$\beta\rho^2$ for sufficiently small fixed $\beta>0$. Each remaining
rate is at most $C\rho^2$, so our sublist $F$ has at least
$c\rho^{-3}$ keys. Each of them has $e_p(t)\ge c_1\rho^4$ since
$\beta\rho^2\le |w_p(t)|\le2x_p(t)|B_p(t)|$. Keep $F$ fixed.

Go back to $a=T-L\rho^2$. For fixed large $L$ and sufficiently late
$t$ this is after $r$. We have
$$
 \sum_{p\in F} e_p(a)\le \frac{\rho^2}{\eta^2}Y(a)
      \le \frac{M\rho}{\eta^2\sqrt L}.
$$
Choose $L$ large enough that
$S=\sum_{p\in F}(e_p(t)/4-e_p(a))\ge c_2\rho$.

The [common growth lemma](../APulso/CutReceive.lean) follows each row
between a quarter and a half of its own later energy. Sum the energies
clipped to these strips. The sum rises by at least $S$. At each date
its upper right slope costs at most the sum of positive growth rates
inside the closed strips. An individual row can leave and return.
A straight line of slope less than $S/(t-a)$ cannot bound that sum
of clipped energies from its initial value all the way to $t$.

More precisely, let $B\ge0$ bound each growth rate and $\delta>0$ bound
positive forcing work on $F$ throughout $[a,t)$. If
$$
 (2\delta\,\#F+NB)(t-a)<S,
$$
then at one $y\in[a,t)$ more than $N$ rows in their strips grow at
rate above $2\delta$. Their nonlinear work exceeds $\delta$ because
heat removes energy. This is `receive_together`. Use $B=C\rho^2$,
$\delta=\gamma\rho^2$ and $N=\gamma\rho^{-3}$. A sufficiently small
fixed $\gamma\le\beta$ works since $t-a=(L-1)\rho^2$, and the
force costs only $O(\rho^7)$ per row.

## How long do they agree?

For a step $h>0$ with both dates attained and $k\le h^{-1/2}$,
a coefficient of $u\otimes u$ changes by $O(\sqrt h)$.
Expand the product difference. When the unchanged factor has
frequency at most $2h^{-1/2}$, its amplitudes sum to $O(h^{-1/2})$
and each difference costs $O(h)$. Otherwise both keys have length
at least $h^{-1/2}$ and the two squared tails give the same result
by Cauchy–Schwarz. Thus $|\Delta B_p|\lesssim k\sqrt h$. The row
equation gives
$$
 |\Delta w_p|+|\Delta e'_p|\lesssim h+\sqrt h/k+k^{-7}.
$$
Indeed $k^2|\Delta e_p|\lesssim h$. Bound both force values
separately. No time derivative of the force is needed.

Choose $0<d<1$ with $K\sqrt d\le1$ and reduce it as needed.
For sufficiently late $t$ and $h\le d\rho^2$
the last display costs at most $\delta/2$ in the chosen annulus.
By [receive_give_intervals](../APulso/CutReceive.lean) more than $N$
rows receive and grow throughout $[y,y+d\rho^2]$ and those same rows
give and shrink throughout $[t,t+d\rho^2]$. All four margins are
at least $\delta/2$.
The intervals cannot touch because the signs are opposite.

Reducing $d$ also makes the energy change on either interval
at most $c_1\rho^4/16$. Between any point of the first interval and
any point of the second, the energy increase is therefore at least
$c_1\rho^4/4$. The net nonlinear receipt has the same lower bound
up to a change in constant since integrated forcing costs $O(\rho^7)$.
The receipts from $r$ are positive on both intervals too, since
$e_p(r)=O_r(\rho^{10})$. The matched rate stays at least $\delta/2$
throughout the second.

So we can erase even a small fixed multiple of $\rho^{-3}$ keys and
still have a positive fraction of the annulus changing roles together.
This is a statement about a subset of the rows in (155). Keep the
original list for (154). We have located no common first reversal.
The [unrestricted result](two-tallies.md) chooses its own list and
gives no uniform duration. The [exterior swirl test](periodic.md#a-stronger-test-on-the-forced-swirl)
forces $\rho Y$ to diverge, outside the hypothesis here.

## Can one scale be skipped?

There is a second way to get the large late reading. It gives a
date with $\ell^2\le T-t\le L_0\ell^2$ for **every** sufficiently
small $\ell>0$, for one fixed $L_0$. It produces its own list.

On a miss, [the lower slope bound](../APulso/CutSlope.lean)
gives $Y\ge c_0/\rho$ near $T$. Cut at $R=\eta/\ell$. The low
slope estimate above costs $O(\eta/\ell)$. Fix $\eta$ small.
On $[T-2\ell^2,T-\ell^2]$ the high rows then lose at least
$c_3\ell$ to heat in total. Go back to $z=T-L_0\ell^2$ with
$L_0>2$. The energy above $R$ at $z$ is at most
$M\ell/(\eta^2\sqrt{L_0})$. Choose $L_0$ so large this costs less
than half the heat loss. Integrated forcing costs $O(L_0\ell^2)$.

Apply the energy balance above $R$ on $[z,T-\ell^2]$, by subtracting
the finite low modes from the whole balance. Net nonlinear receipt is
at least a fixed multiple of $\ell$. At some date in the interval,
the high rows therefore receive on balance at rate at least
$c_4/\ell$. Since nonlinear work sums to zero, the sum of all
outgoing rates is at least as large.

Apply the annulus selection to $[-w_p(t)]_+$ at that date, using
$\rho(t)\ge\ell$. The retained rows have energy at least
$c_1\rho^4$. Heat helps their loss, forcing costs $O(\rho^7)$,
and the energy at $r$ is $O_r(\rho^{10})$. Thus they pass both
earlier tests and have matched rate at least a fixed multiple of
$\rho^2$. The same two-interval argument applies.
