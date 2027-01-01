# What did the transporter receive?

Suppose a [forced run](../APulso/TerminalRows.lean) on $[s,T)$
[misses](../APulso/TerminalJoin.lean) $T$. Stop the film at any
attained $b_0<T$. For each Fourier key keep its largest amplitude so
far, with an allowance for what the force can do all the way to $T$.

Now ask for a hundred new rows. They should receive and grow together,
then give and shrink together. Demand a millionfold increase over the
old allowance from **all three** participants in every transfer we
count. Could a familiar transporter still have arranged everything?

[We can keep the two tallies](../APulso/CompanyFinal.lean) with those
terms crossed out. We can ask for any finite number of rows and any
finite growth factor. At the giving date, take one surviving transfer.
The giver, the recipient and the transporter have each received positive
net nonlinear work since **every** date in the old film.

We can also ask to see them receive. The distinction matters. A net
balance describes two endpoints. Here we get earlier dates with
positive nonlinear work **and actual growth**, and a lower bound on
the integral of the two rates matched together.

Taking the second step on both inputs gives [thirteen transfers](thirteen.md).
The seven below use a reserve fixed before choosing the late window.
The stronger test buys an extra allowance on that window.

## Seven transfers

Here is one way to read [the result](../APulso/CompanyInputs.lean).
Choose a row $i$ from the common group and look at it giving at $y$.
The count is the same if we look at it receiving at $x$.

| When | What we ask to see | Transfers |
|---|---|---:|
| At $y$ | A negative order at $i$, with inputs $p$ and $i-p$ | 1 |
| Before $y$ | A positive order at $i$, one at $p$ and one at $i-p$ | 3 |
| Before the positive order at $i$ | A positive order at each of its three participants | 3 |

The order at $i$ in the middle line has its own two inputs. So
each of the three names in the last line had to receive before that
particular order. Dates decrease along a line of descent. Different
lines can use different dates. All the dates are **after** $b_0$.

Sample one representative from each of $j$ classes in the common
group. Make the seven choices at **both** observations, for every
sampled row. [`missed_fresh_histories`](../APulso/CompanyInputs.lean)
lets us insist that all $28j$ input slots use [different classes](../APulso/CompanyCount.lean),
identifying $p$ and $-p$. They avoid the sample and a prescribed
finite list $H$ in both signs. The output of an earlier order is
deliberately a participant in the order that called for it.

For a hundred sampled rows this gives **1,400 transfers and 2,800
different input classes**. An input can be an unsampled member of the
common group. The rate estimates below are for the group as a whole.
An individual transfer can have very small work.

The question about a common transporter, the stronger rate tests,
the history test and the control below come from ChatGPT's note
*Who has to be there?* The two earlier levels use additional estimates
on the recorded motion. The proof neither identifies a parcel of energy
through the orders nor evolves a new motion after deleting them.

## What the common rows carry

Use [the two tallies](two-tallies.md) with any fixed attained start
$r$. The doubled energy at $i$ is $e_i=|u_i|^2$, the nonlinear work
is $w_i$, and $n_i,m_i$ match positive work with growth and negative
work with shrinkage respectively. Both readings also require net receipt
and growth since $r$. Use the clock $L\ge1$ from the split $a<t<b<T$,
with $d=t-a$, $h=b-t\le T-b$.

In [`missed_orders`](../APulso/CompanyFinal.lean) we get positive
constants $\eta,\mu,\delta,\kappa,\chi$ depending only on the run and
$r$. **Choose all five before** the old film, the growth factor
$A\ge1$, the allowed fractions $0<\lambda,\varepsilon<1$, the number
$k$ of additional erasures, the deadline, the forbidden rows, the
headcount and the desired raw rate.

On an arbitrarily late fresh list $F$, at dates $x\in(a,t)$ and
$y\in(t,b)$, let $S$ be the rows passing both protected tests.
We can demand more than $j$ classes in $S$. Set
$$
 R=\sqrt d\sum_{i\in S}n_i(x),\qquad
 G=\sqrt h\sum_{i\in S}m_i(y).
$$
Then [the same group](../APulso/CompanyRead.lean) satisfies
$$
 R>\delta,\qquad \sqrt L\,G>\delta,\qquad R^4G>\delta .
$$
Both unscaled sums can exceed any prescribed number. For the second,
$\kappa L\sqrt h$ is at most the score on $[t,b]$, which is bounded
uniformly on attained intervals. Thus $\sqrt{Lh}=O(h^{1/4})$.
The conclusions also hold on replacing $\sqrt h$ in $G$ by
$\sqrt{T-y}$.

The scaled whole-list readings exceed $\mu$. At each observation
the common group carries at least [a fraction](../APulso/CompanyFraction.lean)
$\chi/L^3$ of the corresponding reading on $F$. Thus a bounded clock
gives a fixed positive fraction of **each**. With an unrestricted clock,
a uniform fraction and a lower bound on the duration of the two open
intervals remain open.

At least $\eta$ of the [joint credit](../APulso/CompanyCredit.lean)
survives all three scaled tests, both whole-list thresholds and the
count test, with equal and reflected pairs excluded. It is still
bounded above by the original sum of the smaller entries. The common
set can change with the pair of dates contributing to that integral.

## Retire everyone we named

[`missed_inventories`](../APulso/CompanySequence.lean) lets us repeat
the experiment indefinitely. Include the entire last block in the
next inventory and retire its rows. Even the earliest receipts for
the new block are later than the end of the old one.

With $k\ge 4(|H|+29j)$, [`missed_retirements`](../APulso/CompanySequence.lean)
also retires **every input to every one of the chosen transfers**.
At the next step all these names are forbidden in either sign at
every position in the new sample and its histories.

Write $m$ for the number of classes retired so far. The next total
is at least $m+29j$ by `SampledBlock.new_classes`. Ask for $j=m+1$
each time. The next total is then at least $30m+29$. Each new sample
alone outnumbers all the classes retired so far. We can increase the growth factor
and the two rate demands, decrease the permitted errors and take the
cutoffs up to $T$, all in this one sequence.

## How much history to cross out

Write $x_i=|u_i|$, $E=\sum_i e_i$ and $Y=\sum_i |i|^2e_i$. For an
amplitude list $V$ vanishing at zero put
$\|V\|_{h^j}^2=\sum_i |i|^{2j}V_i^2$. Take a nonnegative even
[inventory](../APulso/HistoryInventory.lean) $V\in h^2$ with
$$
 V_i^2\ge e_i(q)+\int_s^T |g_i|^2/|i|^2,\qquad s\le q\le b_0,\quad i\ne0 .
$$
A majorant suffices. At any later date $z<T$ with $x_i(z)>A V_i$,
the row equation gives
$\int_q^z w_i\ge e_i(z)-V_i^2>0$ for every old $q$.
This also gives $e_i(z)>e_i(q)$.

In a transfer at $i$ the transported key is $p$ and the transporting
key is $i-p$. For a larger even allowance $B\ge V$, keep a term only
if $x>A B$ at **each** of its three keys. Also allow any $k$ further
orders erased at that output and date. Put
$$
 C_i(B)=(B*x)_i,\qquad I_i=\sum_p |p|^2 x_p^2 x_{i-p}^2 .
$$
An [absolute work bound](../APulso/HistoryTransfer.lean) for input
failures and the extra list is
$$
 D_i(B)=4A|i|x_i C_i(B)+2x_i\sqrt{k I_i}.
$$
Add $2A|i|B_i(x*x)_i$ to cover output failure too. Call the result
$D_i^*(B)$. At each principal observation we charge this entire amount,
even when fewer terms are missing.

Throughout the [two common open intervals](../APulso/HistoryTogether.lean)
we have $D_i^*(B)<\lambda n_i$ on the first side and
$D_i^*(B)<\lambda m_i$ on the second. Both the signed work and the
instantaneous rate computed with that work keep more than
$1-\lambda$ of the matched rate in the required direction.
[Net work stays positive](../APulso/HistoryNet.lean) between any two
such observations, even with measurable changes of the extra list.
The energy at the later date is higher on the actual motion.

The history rule alone [preserves reversal](../APulso/HistoryReversal.lean).
Transfers internal to $S$ cancel since reversing a transfer reflects
the transporter and exchanges the endpoints. Thus the group imports
from outside at the first date and exports at the second, while still
importing on balance between them. Extra deletions chosen separately
at each output can break this cancellation.

## Why a participant has a prior receipt

For a possible input allowance $U$ define, off zero,
$$
 J_i(U)=3U_i^2+\frac6{\lambda^2}\int_{b_0}^T C_i(U)^2+
   \frac{2k}{\lambda^2|i|^2}\int_{b_0}^T I_i .
$$
Suppose $U$ covers the old amplitude and the force as above. If
$e_i(z)>A^2 J_i(U)/\varepsilon$, let $\tau$ be the last time in
$[b_0,z)$ with $x_i(\tau)=A U_i$. On $(\tau,z]$ the output passes.
[Spending the heat term](../APulso/HistoryEarlier.lean) on the force
and the two parts of $D_i(U)$ gives
$$
 \int_\tau^z [\min(e'_i,w_i-D_i(U)/\lambda)]_+
       >(1-\varepsilon)e_i(z).
$$
At a positive contribution the actual row grows, $D_i(U)<\lambda w_i$,
and a positive order with all three keys above $A U$ survives every
allowed list. The earlier error comparison is with positive work.
The stronger matched comparison applies at the principal observations.

Apply this calculation twice.

1. Use $U=V$ and [choose $B$](../APulso/HistoryReserve.lean)
   with $J_i(V)\le\varepsilon B_i^2$. The convolution with $V\in h^2$
   [has a full derivative](../APulso/HistoryMix.lean) in integrated
   square, and $\sum I_i=EY$. Hence $B\in h^1$. Every participant in
   every retained principal order has an earlier receipt with input
   test $A V$.
2. Use $U=B$ and put $E_i^*=A^2J_i(B)/\varepsilon$. This time
   [the estimate](../APulso/HistorySecond.lean) gives
   $\sum |i|E_i^*<\infty$ by
   [the convolution bound (47)](../APulso/SupplyConvolution.lean).
   On a common **output** row we can demand $e_i>E_i^*$ throughout
   both intervals. Its earlier receipt then uses the $A B$ test.
   So all three keys at that earlier transfer have
   [still earlier receipts](../APulso/CompanyChain.lean) with the
   $A V$ test.

Here is where the lower frequency cutoff earns its keep. Before
selecting an octave, write $Q=L\sqrt h$ and $q_i=[-\int_t^b w_i]_+$.
The candidate list carries $\gtrsim Q$ loss, with
$|i|Q\gtrsim1$ and $q_i/2\le v_i=e_i(t)$. Drop a row if
$E_i^*>\sigma v_i/4$. On dropped rows $q_i\le8E_i^*/\sigma$.
After excluding a finite list,
$$
 \sum_{\rm dropped} q_i \lesssim Q\sum_{\rm dropped}|i|E_i^*
$$
can be made as small a multiple of $Q$ as desired. This
[cut](../APulso/HistoryFloor.lean) precedes the choice of octave.
Both strips lie above $\sigma v_i/4$.

The seven choices use the erasure budget as a selection rule.
Each forbidden key and its reflection rule out at most four transported
keys at a fixed output. [Incompressibility](../APulso/HistoryFresh.lean)
keeps the inputs of a nonzero order nonparallel. Start with $H$ and
the $j$ sampled rows. Retire the two inputs of each selected transfer
before the next choice. The budget $k=4(|H|+29j)$ suffices.
We may make this choice because the amounts are fixed before $k$.

## How to pay for the principal observations

There is no assumption that $B$ is absolutely summable. On any
finite list of outputs above $N\ge1$,
[the band estimate](../APulso/HistoryBand.lean) gives
$$
 \sum D_i^*(B)\le
  6\sqrt{312}\,A\|B\|_{h^1}\frac{Y}{\sqrt N}
       +2\sqrt{kE}\frac{Y}{N}.
$$
Use (47) on $B*x$ for failed inputs and on $x*x$ for failed outputs.
For the extra list use $\sum I_i=EY$ and band energy at most $Y/N^2$.

In the selected octave write $Z=\sum q_i$ and $D=\sum q_i^2/v_i$
before the earlier cut. Put $\xi=N\sqrt h$, $\Lambda=L\xi^3$,
$\beta=Z/Q$, $\theta=D/Z$. The [octave choice](../APulso/CompanyBand.lean)
retains the two-tally price and adds
$\beta^{16}\gtrsim\xi$ and, for $\Lambda\ge1$,
$\beta^{15}\Lambda\gtrsim1$. The thresholds sum geometrically
over the candidate octaves.

Let $P_I,P_J$ be the integrals of the absolute work bound summed over
the list on $I=[a,t]$, $J=[t,b]$. Write $\Delta=\int_a^b Y$.
To square either bill use the clock on one copy of $\int Y$ and
$\Delta$ on the other. The [two prices](../APulso/HistoryScale.lean)
and $d\lesssim h\theta^2/(\xi^4\beta^2)$ give
$$
 (DP_I/Z^2)^2\lesssim\Delta,\qquad (P_J/Z)^2\lesssim\Delta .
$$
For a fixed history, $\Delta$ can be made arbitrarily small by
[waiting](../APulso/HistoryBudget.lean). Charge the early bill to
$v_i$ and the later one to $q_i$. If the thresholds are $c v_i,c q_i$
respectively, the [two cuts](../APulso/HistoryPrune.lean) lose at
most $\sqrt{D P_I/c}$ and $P_J/c$ in $q$. With
$c=\lambda\sigma/1000$ and a sufficiently late start we still have
$Z/4$ after these and the earlier low-energy cut. Subtract
$D_i^*(B)/\lambda$ from each strip rate, take the positive part and
[keep the old normalizers](../APulso/HistoryGuard.lean).

## Measure only the common rows

Here are the estimates that bring the common rates back to the
[two-tally rectangle](two-tallies.md#the-weight-that-finishes-the-estimate).
Write $W$ for the weight on $I$ and $U_i$ for the old normalizer.
Put $H_0=\sum A_i(x)G_i(y)/U_i$, where $A_i$ is the protected earlier
rate divided by $W$, and $G_i$ the protected later rate.

[Set aside](../APulso/CompanyTrim.lean) four lots of at most $Z/32$
in loss. We can require $q_i/v_i\lesssim\theta$,
$q_i\gtrsim Z/N^3$ and
$$
 U_i/v_i\le M_0,\qquad M_0\asymp\sqrt{D L^2N}/Z .
$$
For the third cut use $\sum q_i U_i/v_i\le\sqrt{D\sum U_i^2/v_i}$.
For the fourth, cap the later rate at $B_*v_i$ with
$B_*\asymp hL^2N^3/Z$. The total lost to the cap is bounded by
$\sum\int_J G_i^2/v_i$ divided by $B_*$. Omit rows where this costs
more than $\sigma q_i/4$.

[Reduce each remaining rate](../APulso/CompanyPassage.lean) by a
constant factor so that $0\le P_i\le W A_i$, $0\le Q_i\le G_i$ and
$\int_I P_i=\sigma v_i/10$, $\int_J Q_i=\sigma q_i/4$.
Then
$$
 K_0(x,y)=\sum_i P_i(x)Q_i(y)/v_i,\qquad
 \iint K_0\ge\sigma^2 Z/320,\qquad K_0\le M_0 W H_0.
$$

A summand can be positive only on the intersection of the protected
lists. Let $X,Y_0$ be raw thresholds for the sums of $W A_i,G_i$
over that intersection. [Cauchy on the active rows](../APulso/CompanySmall.lean)
and then on the rectangle bounds the squared integral of $K_0$ lost
to the first test by $O(X d h^2 L^2 N^3)$, and to the second by
$O(Y_0 d h\theta L^2 N)$. In the second inequality use $K_0/W$
and $\int_I W^2\lesssim d$. The
[thresholds](../APulso/CompanyThreshold.lean) can be chosen with
$\sqrt d X\gtrsim\beta^3/\xi$ and
$\sqrt h Y_0\gtrsim\xi^3\beta^4$. Their product with the first
factor taken four times costs $\beta^{16}/\xi$.

For the stronger giving threshold the
[output estimate](../APulso/CompanyOutputs.lean) for the nonlinear
term $\mathcal B$ is
$$
 \left(\sum_i c_i|\mathcal B_i|^2\right)^3
 \le 54^3 B_*^2\left(\sum_i c_i\right) Y^6,
 \qquad 0\le c_i\le B_* .
$$
Split at the length of the transporting key. Below a cutoff $R_0$
use the reciprocal squares bound. Above it spend a derivative on each
input. Balance the resulting $52B_*R_0$ and $2\sum c_i/R_0^2$
by $R_0^3=\sum c_i/B_*$, treating zero weights separately.
Use $c_i=Q_i(y)/v_i$ on the common rows. Taking roots before
[integrating](../APulso/CompanyGiving.lean) lets us spend
$\int_I Y\lesssim L\sqrt d$. The
[scale calculation](../APulso/CompanyScale.lean) permits the further
threshold $c/\sqrt{Lh}$ on raw giving with small fixed $c>0$.

On the [remaining region](../APulso/CompanyBlock.lean) the integral
of $K_0$ is at least $\sigma^2 Z/640$. Thus by
[the direct comparison](../APulso/CompanyTest.lean),
$$
 \iint_{\rm remaining} H_0^2
   \gtrsim \frac{Z^2}{M_0^2 dh}
   \gtrsim \frac{\Lambda\beta^5}{\theta^3}\gtrsim1 .
$$
Now apply the two whole-list tests, count the active names and remove
equal and reflected pairs. The whole-list tests cost their squared
thresholds. The other exclusions cost at most $2j+2$ copies of the
later diagonal, which tends to zero on late rectangles.

## A control and the second step on both inputs

Put $m$ different names in each cell of a $q$ by $q$ array.
Activate one horizontal row of cells per early slot and one vertical
column per later slot. Slots have length $1/q$. Pay each active name
$1/(m\sqrt q)$ per unit time.

There are always $m$ common names. Both whole readings are $\sqrt q$,
both common readings $1/\sqrt q$. After omitting equal pairs, the
restricted square pays $(1-1/m)/2$ and the pair credit $1-1/m$.
Take $m=q$ and let $q$ grow. So the count and the older credit alone
allow both common rates to vanish. The estimates on the motion do
additional work.

What happens if we start the **second** demand at both inputs,
including every transporting key? The output proof gets to drop a row when its second
allowance is expensive. An input can appear at many outputs. The
weighted tail used for the output cut does not by itself give the
same estimate on all those appearances. [The additional estimate](thirteen.md#the-price-of-using-a-name-many-times)
charges all the outputs above a lower cutoff together. It gives thirteen
orders per observation and 52 distinct input classes per sampled row.

## Check the result

From the repository root run

```sh
lake build APulso.CompanyInputs APulso.CompanySequence APulso.HistoryNet
python3 -B examples/check_company.py
```

In Lean, the following declarations expose the tests and their order.

```lean
import APulso.CompanyInputs
import APulso.CompanySequence
import APulso.HistoryNet
open APulso.CutFlow

#check missed_orders
#check CompanyBlock.read
#check CompanyReading.histories
#check Orders.participants
#check Orders.net
#check missed_fresh_histories
#check FreshHistory.count
#check missed_inventories
#check SampledBlock.new_classes
#check missed_retirements
#print axioms missed_fresh_histories
#print axioms missed_retirements
```
