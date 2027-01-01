# How much of a flow must we remember?

**A finite message suffices at every fixed positive accuracy.** Announce
the extra kick first. Let the writer inspect a finite history, write the
message and put the history away. Only then name an earlier mark. The
reader can estimate the effect of inserting the kick there using the
message and a time bin for that mark alone.

This holds for interacting Toromi flows. The number of bits is independent
of the number and spacing of interventions. The [exact sign experiment](causal-archaeology.md#4-a-single-late-question)
asked the reader to distinguish effects however close to zero.

## The experiment

Use the [switch-off conventions](switch-off.md). In particular
$W_j(v)=\sum_{k\ne0}|k|^j|\widehat v(k)|$, and the action $A$
accumulates at rate $W_0(u)^2$ during coasts.

Fix the opening field $a$, a time ceiling $T$, a kick $d$, a margin $m>0$
and an absolute error $\varepsilon>0$. Take any attained history $h$ of
duration at most $T$, with signed kicks $d_j$ satisfying

$$
3\left(\sum_j W_{-1}(d_j)+W_{-1}(d)\right)\le G(a)-m .
$$

Write $Q=e^{-A}G(u)$ at the end of the original history. A cut $i$
falls between instructions, including at either end. Insert $d$ there
and replay every subsequent duration and signed kick. Recompute the
velocities and the accumulated action. Denote the resulting reading by
$Q_i$. The required answer is

$$
F_h(i)=-\log Q_i+\log Q.
$$

The [main theorem](../APulso/Clock.lean) is `History.insertion_memory`.
The record need only determine the physical times of the requested marks.
`History.clock_memory` gives a reader for every cut, with the time bin as
its only input besides the bits. Both are existence statements with exact
real data and an honest writer. The proof guarantees accuracy on every
history. It gives no procedure for authenticating a message or computing
real Navier–Stokes trajectories.

## What must agree before the question arrives?

At a fixed public record, histories receiving the same message must
satisfy

$$
|F_h(i)-F_{h'}(i)|\le 2\varepsilon\qquad\text{at every common mark }i .
$$

This condition also suffices. At the chosen mark take the midpoint of
the infimum and supremum of all answers compatible with the record and
message. The extrema need never be attained. A partition into at most
$2^b$ labelled groups per record is thus equivalent to a $b$-bit scheme.
[The decoder criterion](../APulso/Accuracy.lean) is `approxWithBits_iff`.

The estimate need not come from any surviving history. In the
[two-loop experiment](../APulso/Repair.lean), the two possible changes
upon withholding kick two are $\pm 1/4096$. At tolerance $1/4096$ the
unique common estimate is zero. The distinction between an estimate and
a surviving witness, and the timing of the question, follow Dovetail's
*How Deep?* §37 and *Which Ten?* §§15 and 20.

## Moving the insertion through the flow

**A common future preserves the stability constant.** For a finite
program $P$ write $V_P(u)$ for the discounted reading starting afresh at
$u$. Extend this function by zero on failure. For every $P$,

$$
0\le V_P\le1,\qquad
|V_P(u)-V_P(v)|\le3W_{-1}(u-v).
$$

Induct backwards. A common kick translates both fields. For a coast,
Toromi's stopped comparison controls the discount gap plus the discounted
field gap until first contact at distance $1/3$. At contact the bound
covers every remaining payoff in $[0,1]$. Otherwise apply the inductive
estimate to the suffix at the attained endpoint. The same argument
prices a reference trajectory with a residual even with the suffix
attached. See [payoff_lipschitz and payoff_residual](../APulso/Payoff.lean).

Consequently $|Q_i-Q|\le 3W_{-1}(d)$ at every cut. Our original budget
implies the weaker sufficient condition

$$
Q\ge m+3W_{-1}(d).
$$

Thus every replay actually succeeds, every $Q_i\ge m$, and the original
action and $|F_h(i)|$ are at most $K=-\log m$. The public answer still
distinguishes failure from a successful zero.
[History.insertion_bound and History.room.attained](../APulso/Insertion.lean)

**A common past supplies the clock.** Moving $d$ across a kick costs
nothing. Across one coast compare the early insertion to the original
coast $u$ translated by the constant field $d$. The translated path ends
at the late insertion. Put $D=W_0(d)$, $U=W_0(u)$ and choose $l>0$. With

$$
M=(1+1/l)D^2+lU^2,
$$

the change of action density is bounded by $M$ and the reference
residual in $W_{-1}$ by $W_1(d)+M/2$. The first estimate pays for the
change in discount. The second enters the residual comparison with
factor three. Integrating and summing across the intervening instructions
gives, for original clock and action readings $(t_i,A_i)$,

$$
c_l=3W_1(d)+\left(\frac52+\frac5{2l}\right)D^2,\qquad
s_i=c_l t_i+\frac{5l}{2}A_i,\qquad
|F_h(i)-F_h(j)|\le\frac{|s_i-s_j|}{m}.
$$

The last factor comes from taking logarithms on $[m,1]$.
[One coast](../APulso/Transport.lean) · [Any two cuts](../APulso/Drift.lean)

## Writing the message

If the action is public, divide $s_i$ into bins of width $m\varepsilon$.
For the clock alone choose

$$
l=\frac{m\varepsilon}{5(1+|\log m|)} .
$$

Even the entire action now contributes at most $m\varepsilon/2$ to
the change of $s$. Divide $c_l t_i$ into bins of width $m\varepsilon/2$.
In either scheme the answers on one history in one bin differ by at
most $\varepsilon$.

For each occupied bin, take the midrange of its answers and quantize it
on $[-K,K]$ with step $\varepsilon$. Each operation costs at most
$\varepsilon/2$ in error. Fill unused entries arbitrarily. One sufficient
width for the clock alone is

$$
\left(1+\left\lfloor\frac{2c_lT}{m\varepsilon}\right\rfloor\right)
\left\lceil\log_2\left(1+\left\lfloor\frac{2K}{\varepsilon}\right\rfloor\right)\right\rceil
\quad\text{bits}.
$$

[The finite table](../APulso/Accuracy.lean) · [Both choices of bins](../APulso/Clock.lean)

## A frequency-independent bound on one shear

On the [scaled shear](causal-archaeology.md#2-reopen-a-marked-intervention)
fix an opening amplitude, an extra amplitude $z$ and a bound $B$ on the
sum of absolute scheduled increments. Give the reader the physical gaps
and kick sizes. The frequency is known. The contribution of the opening
amplitude and the term $z^2/2$ are public. It remains to encode $z$
times the insertion sensitivity from rest.

Let $P_i$ sum the first $i$ kick sizes. Run the amplitude recursion
forwards from rest using absolute kicks to get $p_i$. Run the future
recursion backwards with those same magnitudes to get $g_i$. The rise
of $2P_i-p_i+g_i$ across any step bounds the absolute change of sensitivity.
This coordinate stays in $[0,2B]$. The same binning argument gives

$$
n=1+\left\lfloor 2|z| B/\varepsilon\right\rfloor,\qquad
b=n\lceil\log_2 n\rceil
$$

independently of frequency, horizon and mark count.
[Shear.lossFrom_accuracy](../APulso/ShearAccuracy.lean) checks this for
actual Toromi histories. For $B=1/4$, $z=1/24$ and $\varepsilon=1/384$
the table has nine entries of four bits each.
In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/fixed_accuracy.py` to [test the 36-bit message](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/fixed_accuracy.py)
against independent rational replays at every mark.

## Who chooses the kick, and when?

The general bound depends on $W_0(d)$ and $W_1(d)$. It remains open here
whether a bound using only $W_{-1}(d)$ suffices for an announced kick on
interacting flows, given the full [public record](causal-archaeology.md#the-next-question).

A different question lets the reader choose **both** the kick and the
mark after erasure. There is a first positive case. If the allowed kicks
have a finite set of representatives within $m\varepsilon/6$ in $W_{-1}$,
send one half-tolerance table per representative. The substitution costs
at most the other half by [History.room.contrast_move](../APulso/Drift.lean).
[History.catalogue_memory](../APulso/Catalogue.lean) combines the tables
into one message under the common margin.

For the entire ball $W_{-1}(d)\le r$, [one fixed mark already rules
out a uniform width](late-kick.md) when $0<r\le1/24$ and
$\varepsilon<r/16$. A kick chosen after erasure detects which Fourier
rows it would have cancelled. The construction uses three scheduled
kicks, a common margin of $1/8$ and the full public record.

For the fresh terminal $G$, [one common action scale](window.md) lets
us regularize a late choice from the entire ball and use a finite
catalogue. This comparison removes the independent kick's action
when recovering $G$. The logarithmic contrast above retains that action.
