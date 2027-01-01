# Cross out every row we used

Suppose the motion misses $T$. Fix any attained date $r<T$. We can
find a later interval and a finite list of Fourier rows that give
together on it. Cross out the whole list and all its reflections.
Go past the end of the interval. We can do it again for **the same
positive amount**, however many times we have done it already.

The amount counts pairs. Two rows have to give at the same time to
earn anything. They may have received at different times.

## What to count

Use the periodic equation of [§1.42.17](../paper/A-PULSO.md#14217-how-much-of-the-hand-must-stay-together).
At $q>r$ ask four questions about each row $p$.

* Has it received net nonlinear work since $r$?
* Is its energy higher than at $r$?
* Is it giving nonlinear work now?
* Is its energy falling now?

If all four answers are yes, [write down](../APulso/CutRight.lean)
the smaller of its two current loss rates as $m_p(r,q)$. Otherwise
write zero. Hold the names in $F$ fixed and test them afresh at every
date. For $r<b<T$ put
$$
 M_F(q)=\sum_{p\in F}m_p(r,q),\qquad
 J_F(b)=\int_r^b M_F(q)^2\,dq .
$$

[Every fixed finite list](../APulso/CutMatchedMeasure.lean) gives
a finite answer even up to $T$. [Lean proves](../APulso/CutSquareTest.lean)
that the following three conditions are equivalent for a run on $[s,T)$
with $s\le r<T$.

1. The run joins at $T$.
2. One finite number bounds $J_F(b)$ for **every** finite $F$ and $r<b<T$.
3. The full sum $M(q)=\sum_p m_p(r,q)$ belongs to $L^2(r,T)$.

On a miss, name a budget first. One finite list exceeds it by an
attained date. On a join, a continuous bound from the closed arc
controls the whole sum. The test concerns reaching $T$. The unforced
future after switching off there is [a separate question](periodic.md#keep-the-clock).

## Which part of the square?

Try squaring each entry before adding. This stays finite even on
a miss. Write $E=\sum_p |u_p|^2$ and $Y=\sum_p |p|^2|u_p|^2$.
The nonlinear coefficient at $p$ costs at most $|p|E$, so
$$
 \sum_p m_p(r,q)^2\le 4 E(q)^2 Y(q).
$$
Energy stays bounded and [total dissipation is finite](../APulso/CutDiagonal.lean).
Even the full sum of these squares contributes arbitrarily little
sufficiently late.

Expand the other square. Discard the diagonal and the pairs of a
row with its reflection. What remains is the sum over ordered pairs
$$
 P_F(q)=\sum_{p\in F}\ \sum_{\substack{k\in F\\ k\ne p,\ k\ne -p}}
              m_p(r,q)m_k(r,q).
$$
By $2xy\le x^2+y^2$, the discarded part costs at most twice the
sum of the individual squares. Thus condition 2 works just as well
with $\int_r^b P_F(q)\,dq$. This is [`pair_criterion`](../APulso/CutCoincidence.lean).
There is no requirement that one pair keep contributing or that
either member give directly to the other.

## How to get the next interval

Let $\rho(t)=\sqrt{T-t}$. Suppose $\rho Y\ge c>0$ eventually.
[Every miss](../APulso/CutSlope.lean) supplies $c=1/8192$.
Start at one of the arbitrarily late dates $t$ from
[the version of (154) with this $c$](../APulso/CutRightWitness.lean).
Stop at $b=T-(T-t)/4$.
The clock $\rho$ has halved. On the list from that proof the sum
of the peaks exceeds $(c/16000)\rho(t)/2$. Each peak costs at most
the integral of positive outward work on its row.

Why can we require all four tests? [For fixed $r$](../APulso/CutOutMatched.lean)
the outward rate they omit is at most $K_r$ in total, uniformly in
the date and list. Take the right derivative of the comparison
between net losses and peaks on a finite list. The omitted work
through this interval costs at most $K_r\rho(t)^2$. For sufficiently
late $t$ we have
$$
 \int_t^b M_F(q)\,dq > (c/64000)\rho(t),\qquad
 \int_t^b M_F(q)^2\,dq > (c/64000)^2 .
$$
The [second inequality](../APulso/CutMatchedSquare.lean) follows by
Cauchy–Schwarz since $b-t\le\rho(t)^2$. A large reading at a single
instant in (155) would leave the duration open.

The list for (154) can lose $\lfloor 1/\rho(t)\rfloor$ keys.
Wait long enough to erase every previously used key and its reflection.
By then the diagonal and reflections can also cost less than half
the last lower bound. Thus [`pair_blocks_avoiding`](../APulso/CutCoincidence.lean)
leaves more than $(c/64000)^2/2$ in pairs on the new interval.

## The tally sheet

In [§12.6 of *There and Back Again*](https://github.com/Protonk/landfall/blob/0ae637a90ae33828bc557e74b4085e2343cd1427/papers/there-and-back-again/THERE-AND-BACK-AGAIN.md#L643-L698),
each eligible opening gets a row and each extra report it waits
for gets a stroke. Every row ends. Yet a group of at least $q/8$
columns, each marked on at least $1/(4q)$ of the openings in a
sufficiently large full block, gives at least $1/32$ stroke per
opening. Choose enough disjoint groups first. One finite width
then defeats the proposed long-run average.

Here the groups are disjoint intervals of time. Take the
[finite union](../APulso/CutTally.lean) of their lists.
All entries are nonnegative, so enlarging the list preserves every
earlier contribution. Stop at the last closing date. All of this
can be read before the missing endpoint.

* **Bounded $\rho Y$.** [Lean gives](../APulso/CutMatchedBounds.lean)
  $M\le B/\rho$ and hence $\int_r^T M<\infty$. On any interval
  of the above form $\int_t^b M_F^2\le 4B^2$. On a miss, we need
  many intervals to exceed a large budget. The [energy gap is zero](../APulso/CutGap.lean).
* **$\rho Y\to\infty$.** Choose $c$ as large as needed. One
  arbitrarily late interval suffices, even counting only pairs.
  The [forced swirl](periodic.md#a-stronger-test-on-the-forced-swirl)
  gives a conditional example. These two cases leave room for
  oscillation.

Do the givers also receive together? The [second tally](two-tallies.md)
credits each pair with the smaller of its receipts and gifts. On every
miss, arbitrarily many of the same rows share two open intervals.
An upper bound on $\rho Y$ also lets us ask [how long the intervals
last](receipts.md) for the rows of (155).
