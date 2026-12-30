# Who supplies both inputs?

[The argument in the paper](../paper/A-PULSO.md#131-which-cancellations-last-a-whole-coast) begins with an unforced
shear. In §1.32 it goes back to an actual forced run. This note records
how the question changed during a discussion with Opus 5.6 at high
effort and the subsequent exchange of problems between the teams.

## Three ways to be independent

In [Step 5 of *One Bit Is All You Need, And You Ain't Got It*](https://github.com/Protonk/underhand/blob/c69eaa2eb7c180082600a93f8e328518caab34f1/paper/one-bit-is-all-you-need-and-you-aint-got-it.md#5-what-date-have-we-found),
one can choose the signs separately. For the infinite series,
how many binary places of a distance reveal the sign of harmonic
$N=2,4,8,\ldots$ relative to the first? In the estimate, the
coefficient of $N^2$ is the age in half-lives of the first term.
None of the velocity rows needs a product of two others to keep
it going.

We tried an example in which products really do supply the tested
outputs. A common horizontal shear can give each of many vertical
outputs as many linearly independent contributions through time as
we like. At release those contributions can all agree. The first
$m$ derivatives, counting the value, give a Vandermonde determinant
at $1^2,\ldots,m^2$. The same horizontal rows serve every output.
They decay by heat alone.

So we changed the question. How much of the receiving velocity
came through interactions whose **inputs themselves** had to receive
a substantial part of their velocities in this way?

## The two questions put to Opus

In the first question we called a row paid at a date if the heat
integral from a specified set of demanding earlier sources accounted
for at least half its size in norm. We gave Opus an integrated
logarithmic bound on the sum of the remaining row lengths. Could
we discard every contribution to growth of the squared slope
touching even one of those remaining rows?

Opus answered yes, with an important qualification. Cancel the
transport term before separating the rows. In the resulting integral
of three first derivatives we can integrate the derivative off any
one factor. In the original sum the same estimate on an isolated
term can fail. The logarithm fits into the estimate for the logarithm
of one plus the squared slope.

Then we gave Opus the arithmetic we had withheld. Write
$I_k=\sum_{p+q=k}|p|^2|u_p|^2|u_q|^2$. At rows below the threshold
$M\sqrt{|k|I_k}$, the squared source lengths divided by $|k|$ sum
to at most $M^2 E Y$. There is no logarithm here. An induction
that permits **one** previously supplied input now looks possible,
since two unsupplied inputs can be estimated together. Does this
also give **both**?

Opus proposed testing growth of the squared half-derivative norm.
This lets us insist on both inputs at the roots. It also pointed out
why the same argument is difficult to repeat lower down. A mixed
product can use one factor for which we know only the energy and
integrated squared slope. A bound for the entire mixed source in
the desired norm does not follow from those two estimates by the
same multiplication argument. We did not use the proposed scaling
example as a counterexample on a solution.

## After the rotation

One proposed repair was to put the mixed products into the linear
part of an auxiliary equation. That equation can propagate supply
from one output to another. Its solution at $k$ need not certify
earlier supply at the same $k$.

Instead keep heat propagation at the very same row. In (45) follow
one input for a finite number of steps before requiring both. If a
split is excluded, one input lacks the preceding depth and **both**
lack the current one. This gives exactly the two factors in (46).
The second is the quantity being bounded. That is why Grönwall
closes at each fixed depth.

We also changed the direction used in the earlier test. A component
of the full nonlinear coefficient in the direction of a later velocity
could have come entirely from a small excluded term. For example
$(1,\delta)$ has the same vertical component as $(0,\delta)$.
Charge the excluded length against the component in the later
direction itself. This change is essential when following the
history of a particular receiving row.

The resulting trees have many possible branches. After an allowance
for forbidden keys we can select different names at all the
branchings. In §1.32 two relay paths can still pass through the
same row. The estimates apply to each finite depth separately.

## What to subtract before stopping

In [*the master's tools?*, §31d.1, “Which dollar?”](https://github.com/Protonk/Martingale/blob/99550588b162decf6d100a1cb38e9acade2bcc84/paper/the-masters-tools.md#31d1-which-dollar)
Adam credits Fable with two head counts at the last payment.
How many gamblers are seated as the proprietor pays, and how many
just afterwards? Try both counts at **every** payment. If the last
is the $m$th, at payment $i$ both counts exceed their final values
by $m-i$. Their difference is already one. Nobody has to recognize
the last payment.

In [§1.33](../paper/A-PULSO.md#133-can-every-relay-use-fresh-inputs)
we needed to stop a recursion at different stages for different
rows. The omitted array $h_j$ has a contribution from the starting
array $x$ passed through $j$ stages. Carry $x$ through the same
positive comparison without stopping it, giving $z_j$. At the next
step the same $\mathcal K z_j$ appears on both sides of the
subtraction. It cancels exactly even when the comparison itself
has slack. Where a row has already stopped we pay its remaining
$z_{m(k),k}$ separately. These two calculations are estimates of
one motion. The stage counts steps through a proof of supply.

## A long list can cost little

The teams exchanged the two problems at this point. To test the
stopping rule, take a relay from a large key to a short one. The
remaining rank must drop to the smaller of its inherited allowance
and the new row's own cap. To test the selection, arrive at that
short key with a long list of earlier names. A bound on the number
of names can now be useless. But the earlier large keys are cheap
to exclude at the short output. Equation (58) charges their
reciprocal lengths. A whole label modulo the output could also
contain a short key, so this step must specify what gets deleted.

The distinction between finite and infinite lists matters even
when every individual history is finite. Give name $j\ge1$ weight
$2^{-j}$ and allow any singleton as a history. Every finite list
misses some history. Yet the list of all names has weight one
and meets every history. The estimate for infinite lists is what
allows the finite family in §1.33.12.

The bound on the aggregate after deletion raises a quantitative
question. Can we insist on a substantial part of that
aggregate **and** disjoint names across the histories carrying it?

## How often must an input be used?

An Astra reader took this question to OpenAI's *Paths, trees and
grids separate Valiant's hierarchy* (24 November 2026). Look at
the common terminal sites on pages 6–8 and the [change in order of
summation](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/build/path.tex#L185-L222)
just below (6.1) on page 15. The choices may differ for
every summand. What can we still pay for once across all of them?

Here an unordered split may charge its output or either input.
Each choice leads to the same bound because the other two signed
keys determine the whole order. We cannot count a split a second
time just because it has two different histories. The tensor
result itself is never used. In the Fourier problem the two
inputs and the output come from a single velocity.

The first test was one pair per output. Try to defeat it by
using as many pairs as desired at every output, while still
requiring fresh inputs. Equation (61) bounds even this larger
selection. Its contribution can be forced below any prescribed
fraction of $Z$ on the interval where (59) holds.

High counts alone could be explained by tiny pairs. In §1.33.16
erase a pair as soon as it accounts for too much at one of its
three places. This might make further pairs too large elsewhere.
Count backwards at the place charged. All later charges there were
still present at the erasure. The difference of squares pays for
all the rounds and gives (62).

The current pairs in (59) survive a list of weight $A(1+X)$
chosen afresh at each date. Avoidance along a forest in §1.33.1
uses a single list of weight at most $A$. In either case the
motion itself stays fixed.

There is a further test in §1.33.18. Let each input change which
output it serves as often as it likes. Even let the entire choice
depend on the receiving date. In (60) the output array can be
varied independently *in the estimate*. Testing with the selected
lengths divided by squared frequency gives the source norm needed
for the heat integral. The resulting bound (64) concerns what
the current inputs themselves received. It is uniform once the
allowance $U$ is fixed with finite integral against $EY$.

The next test is to ask for all three local comparisons of (59)
on the earlier splits that actually supply those receipts. Their
receiving directions can differ from the current directions at
the date of supply.
