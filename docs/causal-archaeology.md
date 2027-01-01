# Causal archaeology of a flow

*Which questions about the past survive the loss of the history?*

A flow returns to rest. You retain a record of every kick's magnitude
and every switch-off reading at those marks. You may even ask what would
happen under **any** future sequence of coasts and kicks. How much more
would you have to remember to answer one yes-or-no question about a
particular kick, chosen later?

We give examples requiring exactly $k$ more bits for a public menu of
$k$ marks. The original histories can be arbitrarily short, spend
arbitrarily little action and keep a common strict intervention margin.
The effects whose signs we ask for become small too.

The results below concern finite histories. Each argument links to its Lean
module.
In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/archaeology.py` for the [rational
calculation](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/archaeology.py), or jump to the
[main theorem](../APulso/Menu.lean).

## 1. Give the observer every future

Use the [opening conventions](switch-off.md). A history ends at a field
$u$ having accumulated action $A$. For a proposed finite continuation
report the final $Q=e^{-A_{\rm final}}G(u_{\rm final})$, or a distinct
failure symbol if a coast cannot be attained. Start every experiment
afresh at the same cut. The interventions in a proposal are specified
in advance.

**Two histories give the same answers to every continuation exactly
when they end with the same $(u,A)$.** In fact the one-kick answers

$$
R(d)=e^{-A}G(u+d)
$$

suffice. For every nonzero field some Fourier row has positive norm.
Continuity at the initial clock gives positive action on every positive
attained interval. Thus $G(v)=1$ exactly at rest. The unique maximizing
kick is $-u$, and the maximum is $e^{-A}$. The converse follows by
induction on the continuation. At equal fields the same coasts are
attained and add the same action.

This is an identification result with exact answers and unrestricted
admissible kicks. The test separating a pair can depend on both candidates.
[`History.probe_eq_iff` and `future_eq_iff`](../APulso/Response.lean)
check the statement for arbitrary Toromi states.

Consequently a fact about a past history can be recovered from the
entire table of future replies if and only if it is constant at fixed
$(u,A)$. Here recovery means existence of a decoder. We place no bound
on the calculation. The answer itself can be a function of a question
selected after the history has been put away.
[`History.recover_iff` and `predict_iff`](../APulso/Observation.lean)

## 2. Reopen a marked intervention

A different experiment keeps the schedule with a verifier. Change a kick
at an earlier mark, keep every subsequent gap and signed kick fixed, and
recompute all the intervening velocities. This specifies precisely which
counterfactual the observer must answer.

Use the shear $(0,Nx\cos(N\xi_1),0)$ at positive integer frequency $N$,
where $x$ is signed amplitude in scaled units. A move waits for the heat
factor $q=e^{-N^2t}\in(0,1]$ and then adds $d$ in those units. Thus

$$
x'=qx+d,\qquad A'=A+\tfrac12(x^2-(qx)^2),\qquad
L=-\log Q=A+x^2/2.
$$

[`Shear.wave_flow`](../APulso/Shear.lean) identifies the full unforced field.
[`Shear.execute`](../APulso/ShearHistory.lean) realizes every valid list
as an attained history, including the actual sequence of instructions,
action and price. The [public record](../APulso/Archive.lean) contains

- each ordered row $(q,|d|,|x'|,A',C')$, where $C'$ is cumulative
  discounted price,
- the net signed impulse, and
- the complete table of future answers from §1.

All replays below start from the same initial data as the original.

### A kick's contribution depends on where we stop

If $c$ is the list still to come, define $B([])=0$ and
$B((q,d)::c)=q(d+B(c))$. Induction gives the final loss starting
from $(x,A)$ as

$$
L_{\rm here}+xB(c)+L_c(0,0).
$$

Adding an extra kick $z$ here and replaying $c$ therefore changes the
final loss by

$$
\Delta L=zM+z^2/2,\qquad M=x+B(c).
$$

The best extra kick is $-M$. If we switch off immediately, $c$ is empty
and the best kick is $-x$. [`Replay.cut`, `replay`, `best_insert` and
`omission`](../APulso/Replay.lean)

There is a precise symmetry. On identical clocks, pair the signed kicks
of one schedule with the successive post-kick sensitivities $M_i$ of a
second and sum the products. Starting both at rest, interchanging them
leaves the sum unchanged. Pairing a schedule with itself gives $2L$.
[`Replay.reciprocity` and `twice_loss`](../APulso/Reciprocity.lean)

### Withhold the same second kick

From rest apply the following six kicks, the first immediately, the
rest a heat half-life apart. The second loop has orientation
$\sigma\in\{+1,-1\}$.

$$
(d_1,\ldots,d_6)=\tfrac1{48}(2,-3,1,2\sigma,-3\sigma,\sigma).
$$

Both original histories have the same public record, finish at rest
with $L=1/384$ and cost at most $3/4$. Keep the second clock but replace
$d_2$ by zero. The two edited histories both end at $x=1/256$.

| Stop after | $L_{\rm edited}-L_{\rm original}$ |
| --- | ---: |
| Kick 2 | $-1/1536$ |
| Kick 3 | $0$ |
| Kick 6 | $\sigma/4096$ |

At the first return the losses agree but the amplitudes are $0$ and
$1/32$. The later interventions meet that residual field. The final
difference changes sign solely through the orientation of the later loop.
[`DoubleLoop.first_return` and `omission_contrast`](../APulso/DoubleLoop.lean)

One can report the magnitude $1/4096$ exactly. A function of the edited
loss is recoverable precisely when it takes the same value at
$1/384\pm1/4096$. With absolute error allowed, the smallest guaranteed
tolerance for the loss is $1/4096$, attained by reporting $1/384$.
The choice of ruler matters here. These statements are in units of
$-\log Q$. [`DoubleLoop.record_eq`, `recover_iff` and
`estimate_iff`](../APulso/Repair.lean)

## 3. Two ways of recovering the signed history

**Save the signs that matter.** Given signed $x$ and the next trace row,
the identity

$$
2qxd=|x'|^2-(qx)^2-|d|^2
$$

recovers $d$ whenever $x\ne0$. At rest, save one sign bit if the
kick is nonzero. This decodes the entire schedule from a known opening
amplitude. Even simultaneous kicks are allowed if each has a separate
row. [`Replay.readTrace_message`](../APulso/Signs.lean)

**Or allow retrospective experiments.** Suppose the clocks are known
and distinct, and the initial amplitude is given. Fix any $z\ne0$.
At each mark separately, obtain the change $\Delta_i L$
on inserting $z$ just after the scheduled kick. From these answers recover

$$
M_i=\frac{\Delta_i L-z^2/2}{z},\qquad
x_i=\frac{M_i-q_{i+1}M_{i+1}}{1-q_{i+1}^2},\qquad
d_i=x_i-q_i x_{i-1}.
$$

Use $x_{\rm last}=M_{\rm last}$. The middle formula cancels the entire
later contribution using two neighboring answers. It requires
$q_{i+1}<1$. [`Replay.adjacent` and `decode_samples`](../APulso/Recovery.lean)

## 4. A single late question

Fix $n\ge1$, let $r=1/(12n)$, and make $n$ loops from rest. Each uses three
kicks $\sigma r(1,-3/2,1/2)$ with an independent choice $\sigma=\pm1$.
Every kick follows a half-life, including the first wait at rest.
Every sign string gives the same public record. Each block contributes
one departure bit to the first decoder.
[`Loops.book_bits` and `book_trace`](../APulso/Loops.lean) ·
[`Loops.observed_eq`](../APulso/Memory.lean)

Announce a menu of $k$ distinct loops. The sender sees the entire
signed schedule and leaves a fixed-width binary message. Take the
schedule away. Only now select one loop from the menu and ask

> Would adding $r/2$ just after this loop's first kick have increased
> the final discounted switch-off value?

**Exactly $k$ additional bits are necessary and sufficient.** The answer
is yes exactly for a negative opening kick. To see why, each later
block contributes $\pm 3r/16$ to the backward recursion for $B$ and
multiplies the remaining contribution by $1/8$. Thus the suffix beyond
the marked block has $|B|\le3r/14$. At the marked cut
$M=3\sigma r/8+B/4$. Substitution gives

$$
\frac{r^2}{28}\le \sigma\,\Delta L\le\frac{19r^2}{56}.
$$

A negative change in $L$ increases $Q$. Every one of the $2^k$ answer
patterns occurs on the same record. Two patterns sharing a message
would disagree on some common choice of loop. Sending the $k$ answers
suffices. [`Loops.comparison_margin`](../APulso/Comparison.lean) ·
[`Loops.menu_iff`](../APulso/Menu.lean)

The original price is at most $3/4$, and each edited price at most $7/8$,
against $G(0)=1$. The original action and duration are

$$
A=\frac{1}{192n},\qquad T=\frac{3n\log 2}{N^2}.
$$

Choose $n$ large, then $N$ large. No fixed bit allowance suffices even
under arbitrarily small ceilings on both quantities.
[`Loops.book_action` and `book_elapsed`](../APulso/Short.lean) ·
[`Loops.short_comparisons`](../APulso/Menu.lean)

## The next question

*The [fixed-accuracy result](fixed-accuracy.md) now answers the first
question below for general finite histories. It answers the frequency
question for a single shear.*

The upper bound on $|\Delta L|$ shrinks with the lower bound. What if a
question must distinguish an effect of **fixed size**?

Fix an initial field $a$, a horizon, a margin $m>0$ and a tolerance
$\varepsilon>0$. Announce one admissible extra kick $d$ in advance.
Allow general histories with $3(\sum_i W_{-1}(d_i)+W_{-1}(d))\le G(a)-m$.
Give the receiver the public record above, using physical gaps and
$W_{-1}$ sizes in place of shear data. A mark will be named after
commitment. The receiver must report the change in $-\log Q$ within
$\varepsilon$ when $d$ is inserted there and the remaining schedule is
replayed.

How many bits suffice independently of the number of marks? Can the
bound depend on $d$ only through $W_{-1}(d)$, even as its frequencies
increase?

A first test is to compare the effects of inserting the **same** kick
at neighboring marks. For a single shear, start from `Replay.adjacent`.
For interacting modes the difficulty is to control those changes using
only quantities the receiver can locate in the record.

---

The late choice of question and the test for a common answer are drawn
from Landfall's [*What a Return Remembers*, §§3 and 6](https://github.com/Protonk/landfall/blob/0ae637a90ae33828bc557e74b4085e2343cd1427/papers/return-remembers/WHAT-A-RETURN-REMEMBERS.md)
and [*What Must Be Put Right*](https://github.com/Protonk/landfall/blob/0ae637a90ae33828bc557e74b4085e2343cd1427/papers/what-must-be-put-right/WHAT-MUST-BE-PUT-RIGHT.md).
