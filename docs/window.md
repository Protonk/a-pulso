# One time scale is enough

How much history must we keep if **both** the intervention and its
time will be chosen after the signed schedule is erased? On the
[three-kick returns](terminal.md), no finite number of bits suffices
at high accuracy. The obstruction requires a supply of runs that spend
a definite amount of action in arbitrarily short intervals.

## The experiment

Use [Toromi's conventions](switch-off.md) for the states, flow $S$ and observable $G$.
A finite history starts at $a$ and ends at $b$ at clock $U\le T$.
Its accumulated action and discounted terminal reading are

$$
A(t)=\int_0^t W_0(u(s))^2\,ds,\qquad Q=e^{-A(U)}G(b).
$$

The integral follows the original coasts. Kicks take zero time.
Fix a radius $r\ge0$, a margin $m>0$ and an absolute tolerance
$\varepsilon>0$. Require $Q\ge m+3r$. In particular the familiar
budget $3(\sum_j W_{-1}(d_j)+r)\le G(a)-m$ suffices.

1. The writer sees the run and saves one binary word of fixed length.
2. Erase the signed schedule. The reader retains $U$ and $b$.
3. Choose **any** $t\in[0,U]$ and **any** state $d$ with $W_{-1}(d)\le r$.
   Insert $d$ at $t$, splitting a coast there if necessary. Replay the
   scheduled increments at their original times.
4. Estimate $G$ of the edited terminal velocity within $\varepsilon$.

Every such replay [reaches its endpoint](../APulso/Physical.lean) with
discounted payoff at least $m$. The target is the unforced future
available **there**. It excludes the action spent reaching that endpoint.

## The theorem

Set $\xi=m\varepsilon/68$ and $\eta=\min(\xi^2,\xi)$. Suppose there
is one $\Delta>0$ such that every original run satisfies

$$
A(v)-A(u)\le\eta
\quad\text{whenever}\quad 0\le u\le v\le U,\quad v-u\le\Delta .
$$

**One finite width works for the entire class.** It can be chosen
from $T,r,m,\varepsilon,\Delta$ before the initial state or the number
of interventions is known. For each opening $a$ there is one reader.
Every run admits a word that works for *all* pairs $(t,d)$.
The edited histories have no window hypothesis.

A common modulus $A(v)-A(u)\le\omega(v-u)$ with $\omega(0)=0$ and
$\omega(h)\to0$ as $h\downarrow0$ supplies this scale at every
positive tolerance. Each history having its own modulus would leave
the writer without a common scale.

* [History.window_memory and History.controlled_memory](../APulso/WindowMemory.lean)
  answer the original numbered-mark question. The
  [public record](../APulso/Visible.lean) determines the terminal state,
  the end time and the requested clock.
* [physical_reader](../APulso/Physical.lean) permits a time anywhere
  inside a coast. It uses the exact clocks and the original endpoint.
  Changing the endpoint by $z$ changes the estimate by at most $3W_{-1}(z)$.
* [History.concentration_of_no_memory](../APulso/Concentration.lean)
  gives a necessary condition for failure. If the raw budget holds
  and no finite width works, then for **each** $\Delta>0$ some run spends
  **more** than $\eta$ on an interval of length at most $\Delta$.
  The run may depend on $\Delta$. The same file applies this test to
  the nonlinear returns at $\varepsilon=r^2/100000$.

The bit count measures extra information about the erased schedule.
The reader has exact real inputs and may solve unforced problems.
The proof gives an existence bound, with no claim of a practical code.

## Let the extra kick run on its own

The full $W_{-1}$ ball permits arbitrarily high frequencies.
For a short time after insertion, compare the edited velocity with the
sum of the original velocity and $z(s)=S_s d$. Let $B$ be the action
spent by the original run on that stretch and $D$ the action of $z$.

On each coast, the missing nonlinear interaction costs at most
$W_0(u)W_0(z)$ in $W_{-1}$. The error in adding their two action
densities costs at most twice that product. The
[residual comparison](../APulso/Mixed.lean) prices the first error
with factor three. Scheduled kicks add the same velocity to both
sides. Thus [across the whole stretch](../APulso/MixedHistory.lean),
for **any common continuation**, the discounted error is bounded by

$$
3(LB+D/L)\le6\xi,\qquad L=1/\xi.
$$

Here $B\le\xi^2$ by the window condition and $D\le1$ by small data,
since $W_{-1}(d)\le r\le1/3$. The comparison includes the separate
discount $e^{-D}$. Approximating this factor by one could cost too much.

Choose a delay $s=s(d)\in[\Delta e^{-1/\xi},\Delta]$ such that
$e=S_s d$ satisfies

$$
sW_1(e)\le\xi,\qquad sW_0(e)^2\le\xi.
$$

Indeed $\int_0^\Delta W_1(S_q d)\,dq\le2/3$, whereas the integral of
$\xi/q$ over the indicated interval is one. Interpolation gives the
second inequality. [regularizing_time](../APulso/Regularizing.lean)
therefore gives a common finite $W_0$ bound for every resulting $e$.

There are two cases, with $h=U-t$.

* If $h\le s$, compare directly with $b+S_h d$. The reader can
  evaluate its $G$ using only the public endpoint and the question.
* If $h>s$, compare at $t+s$ and [move the smoothed kick](../APulso/Delay.lean)
  $e$ back to $t$. Holding it fixed costs at most
  $3sW_1(e)+5sW_0(e)^2+5B/2\le11\xi$. Together the two comparisons
  cost at most $17\xi$ for every continuation, with the same extra
  multiplier $e^{-D}$ on the comparison side.

## Why the multiplier disappears

Suppose all terminal kick tests satisfy
$|pG(x+f)-qG(y+f)|\le E$, where $p\ge m$ and $q\ge0$ includes any
extra multiplier. Test $f=-x$ and $f=-y$. Since $G(0)=1$ and
$G\le1$, these give $|p-q|\le E$. The zero test now gives
$m|G(x)-G(y)|\le2E$. These cancellations are proof devices. They
place no further demand on the reader's kick budget.

[History.replacement](../APulso/Replacement.lean) applies this
[comparison](../APulso/Unweight.lean) with $E\le17\xi$, using up
at most $\varepsilon/2$ in fresh error. The shorter case is finished.
For the longer case the writer still needs to answer for any $e$.

A [finite Fourier cube](../APulso/WienerNet.lean) suffices to cover
the smoothed kicks in $W_{-1}$ to radius $m\varepsilon/24$. Outside
the cube, division by frequency controls the tail using the common
$W_0$ bound. Choose representatives from the family itself. Changing
$e$ by $z$ costs at most $6W_{-1}(z)/m$ in fresh error. For each
representative the writer stores a [table of time bins](../APulso/FreshClock.lean)
to accuracy $\varepsilon/4$. The remaining two errors thus fit in
$\varepsilon/2$.

Initially this argument answers only at numbered marks. Take any
finite set of other times and [subdivide the coasts](../APulso/Refine.lean)
to mark them. This preserves the endpoint, the action profile and
all edited continuation tests. The same reader handles every such
refinement. If every binary word failed somewhere, one bad time per
word would give a finite set on which no word worked. This proves the
[simultaneous claim](../APulso/Physical.lean) for all physical times.

## A limit at a fixed horizon

[limit_reader](../APulso/Pointwise.lean) gives a conditional route
to continuous forcing. Fix $T$ and a common opening. Consider finite
approximations ending at $T$. It suffices to prove three convergences.

| Data | Required convergence |
| --- | --- |
| Original endpoint | $b_i\to b$ in $W_{-1}$ |
| Original action | $A_i(t)\to A(t)$ at each fixed $t$ |
| Fresh edited answer | $G_i(t,d)\to F(t,d)$ for each fixed pair $(t,d)$ |

Assume $e^{-A(T)}G(b)\ge m+3r$ and the same modulus $\omega$ for the
**limiting** action profiles. One finite width and one reader work
for all such limits. There is no prescribed rate of convergence.

The reserve eventually holds with $m/2$. Choose $\Delta$ so the limit
spends strictly less than the corresponding ceiling on intervals of
length up to $3\Delta$. By [monotonicity and finitely many samples](../APulso/ActionSamples.lean),
the approximations eventually obey the ceiling on all $\Delta$ windows.
For a sequence, some word works along an infinite subsequence. Fix
that word **before** fixing a question. The endpoint estimate lets us
pass to the limit for each question separately. Lean proves the same
statement along any nontrivial filter.

### Why the insertion clock matters

From the [lab checkout](../paper/README.md#older-calculations), run
[the clock experiment](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/clock_gap.py) with
`python3 -B examples/clock_gap.py`. Start at rest and do nothing
until $T$. Insert a shear of frequency $N$ and inverse-frequency
mass $r$ at $T-h$. Its fresh reading is

$$
\exp\left(-r^2 e^{-2N^2h}/2\right).
$$

For fixed $N$ the error from rounding to $T$ tends to zero as $h\downarrow0$.
Along $h=(\log 2)/N^2$ with $N\to\infty$, the error is always
$e^{-r^2/8}-e^{-r^2/2}$, even though the original action vanishes.
[Modes.clock_gap and idle_shear_limit](../APulso/ClockGap.lean)
check both statements. An estimate uniform over kicks cannot be
justified by the smallness of the clock error alone.

### The next question

Take one prescribed continuous projected force $f$ in $\dot H^5$
with $3(\int_0^T W_{-1}(f(s))\,ds+r)\le G(a)-m$. For each partition
use its cell integrals as kicks at the right endpoints. Let the maximum
cell length tend to zero.

**For each fixed pair $(t,d)$, does the edited terminal reading
converge, independently of the partitions, to the result of jumping
by $d$ at $t$ and continuing with the same force until $T$?**

**Yes for every $W_{-1}(d)\le r$ under this budget.**
[The construction](background.md#where-the-force-budget-enters)
gives the original and edited paths. [The mesh comparison](continuous.md)
proves all three convergences. Splitting the coast leaves the old
cell impulse at its scheduled endpoint. Subtracting the same pending
impulse on either side of the jump preserves its size and timing.
[The reader](../APulso/ContinuousMemory.lean) works for every
such question with a common original action modulus. Uniform
$\dot H^3$ bounds on initial fields and forces
[supply one](../APulso/ForceMemory.lean).
