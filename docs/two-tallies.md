# Make the same pair earn it twice

Suppose a forced motion misses $T$. Choose any attained start $r<T$.
Name a hundred Fourier rows to ignore. Cross out their reflections
too. Wait as long as you like before $T$.

Now ask for a hundred **other** rows, counting $p$ and $-p$ as one.
Can we see them all receiving nonlinear work and growing on one open
interval, then all giving and shrinking on a second?

[Yes](../APulso/TallyFinal.lean). We can ask for any finite number.
Pick any date on the first interval and any on the second. **Each
of those same rows still has more energy at the second date**, and
has received positive net nonlinear work between the two. Retire
the entire list we used, go past both intervals and ask again.

One [sequence](../APulso/TallySequence.lean) can do this forever.
At step $n$, insist on starting after $T-1/(n+1)$ and ask for
**more classes than there are names on all previous lists combined**.
Both positive amounts below stay fixed throughout the sequence.
Every observation takes place before $T$.

The question comes from the [first tally](tally.md) and the note
*Did they receive together?* The two columns, the clock and the
rectangle below come from ChatGPT's note *Make the same pair earn
it twice*. Here is the argument checked in Lean, including a
restriction on where the pairs can earn their credit.

## What the two columns say

Use the [periodic equation](../paper/A-PULSO.md#14217-how-much-of-the-hand-must-stay-together)
with viscosity one. A [run](../APulso/TerminalRows.lean) on $[s,T)$
has a solution on every closed prefix and projected force continuous
in $H^5$ through $T$. A [join](../APulso/TerminalJoin.lean) is an
extension through $T$ agreeing with the motion on $[s,T)$. A miss
means there is no such extension. Fix $s\le r<T$ throughout.

Write $e_p=|u_p|^2$, $w_p$ for the nonlinear work rate,
$f_p$ for the work rate of the force and $W_p(x,y)=\int_x^y w_p$.
Then $e'_p=-2|p|^2e_p+w_p+f_p$. At $z>r$ first insist on
$W_p(r,z)>0$ and $e_p(z)>e_p(r)$. If either test fails, enter zero
in both columns. Otherwise use the [receiving](../APulso/TallyStrip.lean)
and [giving](../APulso/CutRight.lean) rates
$$
 n_p(z)=[\min(w_p(z),e'_p(z))]_+,\qquad
 m_p(z)=[\min(-w_p(z),-e'_p(z))]_+ .
$$

On a miss, [`missed_two_credit`](../APulso/TallyFinal.lean) gives an
$\eta>0$. **Choose the amount first.** For every $r\le a_0<T$ and
finite forbidden list there are $a_0\le a<t<b<T$ and a finite list
$F$ avoiding those names and their reflections such that
$$
 \sum_{p\in F}\ \sum_{\substack{k\in F\\ k\ne p,\ k\ne-p}}
 \min\left\{\int_a^t n_p n_k,\ \int_t^b m_p m_k\right\}\ge\eta .
 \tag{1}
$$
Pairs are ordered. The smaller entry is taken **before** addition.
A pair that only received together earns nothing, however much the
other pairs gave.

The [joint result](../APulso/TallyFinal.lean), `missed_two_tallies`,
also fixes $\mu>0$ before we name $a_0$, the forbidden list or a
number $j$. The list in (1) lies in one band $N\le |p|\le 2N$.
At some $x\in(a,t)$ and $y\in(t,b)$,
$$
 \sqrt{t-a}\sum_{p\in F}n_p(x)>\mu,\qquad
 \sqrt{T-y}\sum_{p\in F}m_p(y)>\mu .
$$
More than $j$ classes in $F$ share [two open intervals](../APulso/TallyTogether.lean)
about these dates with all the signs and net gains above. The
readings here use all of $F$. [What did the transporter receive?](transporters.md)
measures the simultaneous group's own readings and traces the histories
of the inputs to its transfers. How long the common intervals last
remains open.
The [bounded-slope calculation](receipts.md) asks for quantitative
durations, margins and counts among the rows of (155).

## What can a sheet decide?

For a final date $r<b<T$ let each ordered pair choose its own split.
With the same exclusions put
$$
 \mathcal T_F(b)=\sum_{p,k\in F}^{*}
 \sup_{r<t<b}\min\left\{\int_r^t n_p n_k,\ \int_t^b m_p m_k\right\}.
$$
The supremum is inside the sum. [`tallySheet_criterion`](../APulso/TallyFinal.lean)
says the run joins if and only if **one number bounds all these
sheets** for finite $F$ and $r<b<T$.

On a miss, ask for enough disjoint lists to beat any given budget
at $\eta$ apiece. Each pair can still use its own list's split on
the [finite union](../APulso/TallySheet.lean). All additional
entries are nonnegative. Stop at the last closing date. On a join,
the giving column alone bounds the sheet by
$\int_r^b(\sum_F m_p)^2$, uniformly by the [first square test](../APulso/CutSquareTest.lean).
The test asks only about reaching $T$. The [unforced future](periodic.md#keep-the-clock)
is a separate question.

## Why keep two time variables?

There is a trap in trying to read a large simultaneous group from
(1). Try `python3 -B examples/check_two_tallies.py`. Take one key
per point of a $q$ by $q$ grid modulo a prime $q$. Give each line
$z=mx+c$ one of $q^2$ equal slots in the first unit of time, each
parabola $z=x^2+mx+c$ one slot in the second. Use rate $1/q$ on
the active keys. These are abstract rates with no equation imposed.

Any two points with different first coordinates occur together once
each way. Their ordered minima sum to $1-1/q$. The diagonal on
either side costs $1/q$. Yet a line and a parabola intersect in
**at most two points**. The [control](../examples/check_two_tallies.py)
checks the counts with exact fractions.

Go back to the motion. Write $I=[a,t]$, $J=[t,b]$, $d=t-a$,
$h=b-t$. We will obtain $0\le A_p\le n_p$ on $I$ and
$0\le G_p\le m_p$ on $J$. Put
$$
 U_p^2=\int_I A_p^2+\int_J G_p^2,\quad
 H_p(x,y)=\frac{A_p(x)G_p(y)}{U_p},\quad
 H=\sum_F H_p,\qquad M=\iint_{I\times J}H^2 .
$$
All $U_p$ are positive. In [the expansion](../APulso/TallyRectangle.lean)
each ordered pair contributes
$$
 \iint H_p H_k =
 \frac{\langle A_p,A_k\rangle_I\langle G_p,G_k\rangle_J}{U_pU_k}
 \le\min\{\langle A_p,A_k\rangle_I,\langle G_p,G_k\rangle_J\}.
$$
Either inner product is at most $U_pU_k$. The grid has
$M=(2q-1)/(2q^2)$ with the rates as given. **The equation will
force $M$ to stay above a fixed $\epsilon>0$.**

## Count only pairs in a large group

The [diagonal estimate](../APulso/CutDiagonal.lean) makes
$D=\int_J\sum_F G_p^2$ arbitrarily small late enough, uniformly in
the list. For $E=\sum e_p$ and $Y=\sum |p|^2 e_p$, the bound is
$D\le 4(\sup E)^2\int_J Y$. Make three cuts.

1. Keep only dates with $\sqrt d\sum_F A_p(x)>\mu$ and
   $\sqrt h\sum_F G_p(y)>\mu$. At fixed $x$, the $L^2(J)$ norm of
   $H(x,\cdot)$ is at most $\sum_F A_p(x)$, since
   $\lVert G_p\rVert_2\le U_p$. Interchange the columns for the other test.
   Together [these cuts](../APulso/TallyCrowdRates.lean) cost at
   most $2\mu^2$.
2. Keep only date pairs with **more than $2j$** rows active at
   both dates. On the discarded region $H^2\le 2j\sum H_p^2$.
   Since $\int_I A_p^2\le U_p^2$, [the cost](../APulso/TallyRegion.lean)
   is at most $2jD$. The surviving rows represent more than $j$
   classes even if both reflections occur.
3. Expand on this region and drop $k=p$ and $k=-p$. Each omitted
   term costs at most half the sum of the two later diagonal
   entries. Each row has at most two such partners. This costs
   [at most $2D$](../APulso/TallyCrowd.lean).

Thus the [remaining integral summed over pairs](../APulso/TallyJoint.lean)
is at least $M-2\mu^2-(2j+2)D$. Each contribution is still bounded
by that pair's smaller entry. Take $\mu^2=\epsilon/8$ and wait for
$D<\epsilon/(8(j+1))$. This leaves $\eta=\epsilon/2$ even under
all three restrictions. The group can vary from one pair of dates to
the next. At a successful pair of dates the strict strip and rate
tests on the common rows persist on two open intervals by continuity
and finiteness.

Try repeating the grid's line schedule in the second column. Both
tables of pair entries and $M$ stay exactly the same. Now a line
can meet itself, with $q$ common keys. For $j=1$, thresholds below
one and odd primes, the remaining integral changes from zero to
$(q-1)/(2q^2)$. This is what we can see by restricting the region
before doing the integrals.

## How the motion chooses a clock

Here is the proof of the [lower bound on $M$](../APulso/TallyBlock.lean).
Take the positive part **after** integrating the work,
$$
 S(x,y)=\sum_p[-W_p(x,y)]_+=\sum_p[W_p(x,y)]_+ .
$$
Use the quotient $S(x,y)/\sqrt{y-x}$ to set the clock.
On a miss [the clock lemma](../APulso/TallyClock.lean) gives a fixed $\kappa>0$ and
arbitrarily late $t<b<T$ with $h=b-t\le T-b$ and $L\ge1$ satisfying
$$
 S(x,y)\le L\sqrt{y-x}\quad(r\le x<y\le b),\qquad
 S(t,b)\ge\kappa Q,\quad Q=L\sqrt h .
$$
The first estimate reaches back to $r$. The room after $b$ gives
$\sqrt h\le\sqrt{T-y}$ at every later observation $y\in J$.

* If the quotient is bounded throughout, take a common $L$. The
  [late lower bound on a miss](../APulso/CutWitness.lean) works
  with $b=(T+t)/2$.
* Otherwise choose a closed prefix with a large supremum $L$ and
  an interval attaining more than $7/8$ of it. Intervals starting
  before a given cutoff have bounded quotients by the work bound
  on a closed prefix for short intervals and bounded $S$ for long
  ones. Keep the first half. Subadditivity and the cost of the
  second half leave $\kappa=7\sqrt 2/8-1>0$.

These cases concern the work quotient. Neither assumes an upper
bound on $\sqrt{T-y}\,Y(y)$. Also $Q$ stays bounded because $S$ does.

[Energy balance](../APulso/TallyClockEnergy.lean) on finite sets gives
$E_{\ge R}\lesssim L/R$ and $\int_{I'} Y\lesssim L\sqrt{|I'|}$ for
every interval $I'\subset[r,b]$. For the first estimate maximize
the selected energy on the prefix and look back one diffusion time,
or to $r$ if closer. For the second integrate the low frequencies
and use the high frequency balance, then exhaust the rows.
Constants may depend on the run and $r$. They are independent of
the chosen clock, waiting time and retired list.

Write $B_p$ for the nonlinear term in the velocity equation.
[Apply the convolution estimate](../APulso/TallySpectrum.lean)
to the whole velocity and also to its inputs of length at most
$4N$. For output length at most $2N$ every omitted split has two
long inputs. Their energy pays for the omission. This gives
$$
 \sum_{|p|\le 2N}|B_p|^2\lesssim \min\{L^2N^3,NY^2\},\qquad
 \sum_{|p|\le R}|w_p|\lesssim L^{3/2}R .
$$
Use the two bounds on $B$ on different sides of $t$. Choose $C\ge 1$
large enough for the energy, work, slope and convolution estimates.

## Two energy ranges on the same rows

Set $v_p=e_p(t)$ and $q_p=[-W_p(t,b)]_+$. First [retain a finite
list](../APulso/TallySelect.lean) with loss above $\kappa Q/8$.
Its members have $q_p>0$ and
$$
 \frac{\delta}{\sqrt{Lh}}\le |p|\le \frac K{\sqrt h},\quad
 \sigma=\frac{e^{-2K^2}}4,\quad
 e_p(r)+e_p(a_0)+\int_r^T |f_p|<\frac{\sigma}{1000}q_p .
$$
Here $\delta>0$ is small and $K$ large. Below the lower cutoff $R$
the absolute work costs $O(\delta Q)$. Above $R$ the two opening
energies and the [forcing history](../APulso/TallyError.lean) cost
$O_{r,a_0}(R^{-2})=o(Q)$. We can wait until $R$ exceeds every
forbidden length since $Lh=Q\sqrt h\to0$. After the error test,
energy balance gives $q_p\le 2v_p$. The energy tail at $t$ then
bounds losses above the upper cutoff by $O(Q/K)$.

On $J$ count $G_p=m_p$ only where $\sigma v_p<e_p<v_p$, setting it
to zero elsewhere. On $I$ count $P_p=n_p$ only where
$\sigma v_p/4<e_p<\sigma v_p/2$. If $e_p(a)\le\sigma v_p/4$ then
[the two passages](../APulso/TallyStripPassage.lean) give
$$
 \int_I P_p\ge \sigma v_p/5,\qquad \int_J G_p\ge \sigma q_p .
$$
One ascent pays the first bill. For the second, start at the last
return to $v_p$ before the first hit of $\sigma v_p$, or before $b$
if there is no hit. In the hit case heat alone would leave at least
$4\sigma v_p$. In the other case all net giving before the last
return costs at most the forcing error. The two ranges are separated
by more than that error. The integrated row equation now gives
$W_p(x,y)>0$ for **every** active $x,y$ across the two ranges.

## Pick the band before looking back

In a dyadic band $[N,2N)$ of the retained list write
$$
 Z=\sum q_p,\qquad D_N=\sum q_p^2/v_p,\qquad
 \Lambda=QhN^3,\qquad \alpha=\kappa/100 .
$$
[Choose the band](../APulso/TallyBand.lean) so that either
$$
 (\alpha Q)^5<Z^5\Lambda\qquad\text{or}\qquad
 (\alpha Q)^8\Lambda^2< Z^8 .
$$
If both failed everywhere, each side of $\Lambda=1$ would cost
at most $5\alpha Q$ by a geometric series, since $\Lambda$ jumps
eightfold. This contradicts the retained loss.

Keeping the moment $D_N$ saves a further cut on individual ratios
$q_p/v_p$. We have $D_N\le 2Z$. The giving estimate and
Cauchy–Schwarz in time give
$\sigma^2 D_N\le 4CL^2N^3h^2$ from the first bound on $B$.
[Choose $a\ge a_0$](../APulso/TallyEarlier.lean) and drop rows
too high there. Keep at least $Z/2$ in loss while requiring
$$
 dN^4Z^4\le (32CLD_N/\sigma)^2 .
$$
Indeed, let $\tau$ be the maximum permitted $d$. If $t-a_0\le\tau$,
use $a_0$. The starting heights there are already low. Otherwise
minimize $Y$ in the first half of $[t-\tau,t]$. The integrated
slope gives band energy at most $2CL/(N^2\sqrt\tau)$ at that date.
For rows too high, the sum of their $v_p$ is at most $4/\sigma$
times that band energy. By Cauchy–Schwarz their squared total loss
is at most $D_N$ times this sum, hence at most $Z^2/4$.
The list left is $F$. In the estimates keep $Z,D_N$ from before
this last deletion.

## The weight that finishes the estimate

Put $W(x)^2=1+\sqrt d\,Y(x)/L$ with $W>0$ and use $A_p=P_p/W$.
Then $\int_I W^2\le(1+C)d$. Since both strip rates are at most
$2\sqrt{v_p}|B_p|$, we have [one bound for the two columns](../APulso/TallyCost.lean),
$$
 \sum_F U_p^2/v_p\lesssim
 N\int_I Y^2/W^2+hL^2N^3\lesssim L^2N .
$$
Here $Y^2/W^2\le LY/\sqrt d$ and $hN^2\le K^2$. Integrating
$HW$ recovers the unweighted receipts. By the two passages,
$\iint HW\ge(\sigma^2/5)\sum_F v_pq_p/U_p$. Apply
[Cauchy–Schwarz twice](../APulso/TallyMoment.lean),
$$
 (Z/2)^2\le\left(\sum_F q_p\right)^2
 \le\left(\sum_F v_pq_p/U_p\right)\left(\sum_F q_p U_p/v_p\right)
 \le\left(\sum_F v_pq_p/U_p\right)
       \sqrt{D_N\sum_F U_p^2/v_p}.
$$
Since $(\iint HW)^2\le M h\int_I W^2$, this gives
$$
 Z^4\lesssim M h d D_N L^2N,\qquad
 M\gtrsim \frac{Z^8N^3}{h L^4 D_N^3}.
$$
Use $D_N\le2Z$ in the first band alternative and the finer estimate
in the second. [Both give a positive constant](../APulso/TallyScale.lean)
independent of $L$, the later interval, the cutoff, the retired
names and $j$. This is the $\epsilon$ used above.

## Check the result

From the repository root run `lake build APulso.TallySequence`.
That builds the two tallies and their iteration. To inspect the
hypotheses and dependencies, run `lake env lean --stdin` with
the following input.

```lean
import APulso.TallySequence
open APulso.CutFlow
#check missed_two_tallies
#check missed_together
#check missed_two_credit
#check tallySheet_criterion
#check missed_sequence
#print axioms missed_sequence
#print axioms tallySheet_criterion
```
