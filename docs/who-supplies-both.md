# Who supplies both inputs?

[The argument in the paper](../paper/A-PULSO.md#131-which-cancellations-last-a-whole-coast) begins with an unforced
shear. In §1.32 it goes back to an actual forced run. This note records
how the question changed during a discussion with Opus 5.6 at high
effort and the subsequent exchange of problems between the teams.

## Three ways to be independent

In [Step 5 of *One Bit Is All You Need, And You Ain't Got It*](https://github.com/Protonk/underhand/blob/c69eaa2eb7c180082600a93f8e328518caab34f1/paper/one-bit-is-all-you-need-and-you-aint-got-it.md#5-what-date-have-we-found),
one can choose the signs separately. The same age determines the
change in the logarithmic price of every sign. None of the velocity
rows needs a product of two others to keep it going.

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
branchings. Two relay paths can still pass through the same row.
We do not know how much they can share, or how long they must be.
The estimates apply to each finite depth separately.
