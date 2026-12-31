# Connections

Open the [reading copy](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-trace-tests) at §1.39.3.
Take two proposed traces. What would you have to pay in error to give both
runs the same answer? Follow the blue section numbers in the footnote.
The word **Proof** brings you back here. Each entry links to the printed step,
a Rocq statement and the relevant part of the Lean reading guide.

The paper supplies the equations, conventions and analytic results. These
proofs in Rocq take a few at a time and work out what can be carried to
another question. For example, the argument about two peaks also controls
two minima. The order in which you visit the pages can differ from the
order in which the proofs use one another.

The [Lean client](Return.lean) tests the long return on a prefix solution
in the library. The [Rocq version](Return.v) asks which properties of a
solution that argument uses. Each has its own definitions. Comparing them
and checking the wording against the mathematics is a reader's task.
No translation between kernels is assumed or certified. Both global
regularity questions remain open.

## Checking the notes

From the repository root, with the [paper tools](../paper/README.md),
Rocq 9.3.0 with Stdlib and the project's Lean build available, run

~~~sh
python3 -B connections/check.py
python3 -B connections/test_connections.py
lake env lean -DwarningAsError=true connections/Return.lean
~~~

For a quick check of an existing PDF, use `python3 -B connections/check.py --paper`.
It checks folios, source paragraphs, guide links, printed proof links
and the pages reached from the notes. Steps on a shared page have separate
section labels. The destinations in [passages.txt](passages.txt) were chosen
by hand. The checker follows them from each starting step.
The small regression tests include substituting a different step on
the correct page and moving a marker in the correct paragraph.

The full check compiles the modules in a temporary directory, looks up
the declarations in the compiler index, asks for their assumptions and
runs `rocq check`. The [pins](pins.json) include the printed note, guide
entry, literal statement, assumptions and a digest of the expanded type
including section hypotheses. The inspected Stdlib dependencies are
functional extensionality, classical logic and the two decision principles
for classical Dedekind reals. The per-statement lists identify the subset
used. A change to a definition behind an unchanged name still needs review.

To revise a note, check the passage, the statement and its applications
together. Rebuild the [reading copy](../paper/build.py) after editing the
manuscript. Run `python3 -B connections/check.py --refresh`, inspect the
diff of the pins and run both checks again. A fresh ledger records the
comparison you made. It cannot decide that the words mean the same thing.

The design follows the [connections in Dovetail](https://github.com/Protonk/Dovetail/blob/main/Dovetail/Connections.md).

## switch_off

[§1.3.18](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-attainment) · [Rocq](Return.v#L152) · [Lean inputs](../paper/Check.lean#L162)

At an attained cut the constant-one test reads the positive discount.
The maximum over kicks has this value because a kick can bring the
endpoint to rest. On failure every entry in the estimate is zero and
the endpoint is absent. A flat table then identifies no velocity.
The zero kick tests the observable $G$ separately.

In the [return client](Return.lean), fix the same prescribed force, start,
time interval and earlier date. The positive $G$ test is equivalent to
the [late bound](#matched_peak) together with a state whose rows are the
trace and whose free future is global. The Rocq proof uses the trace law,
injectivity of the rows, the threshold criterion and the positivity law
for $G$ as hypotheses. See also `kick_peak` for the maximum itself.

Now compare two optional endpoints. Choose the cancelling kick for each
present state and any question for an absence.
[`endpoint_recovery`](Return.v#L178) uses `kick_peak` and
[peak_recovery](#peak_recovery) to show that agreement at both questions
is equivalent to equality of the two options. It requires positive
attained discounts, a unique cancelling kick and injective cancellation.
The fallback question assigns no state to an absence.

## peak_recovery

[§1.5.1](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-cancelling-kicks) · [Rocq](Questions.v#L42) · [Lean inputs](../paper/Check.lean#L202)

Give the two tables their own maximizing questions $x,y$. At $x$ the
first table is at its peak, at $y$ the second is at its peak. Agreement
at both gives equal heights by `discount` at error zero. Uniqueness in
even one table suffices to identify the two questions. For attained
histories these kicks are the negatives of the velocities. Injectivity
of the exponential recovers the accumulated action.

Try a [fixed pair of kicks](Edits.v#L97) instead. With unit weights
and disjoint waves of the same radius, either kick $+U_i,-U_i$ gives
$e^{-2}$ on both $+U_j,-U_j$. The initial mass is $2N$ and its square
integrates under heat decay to $2$. The kick $-U_j$ separates the starts,
giving $1$ and $e^{-2}$. This tests the choice of questions.

## edited_price

[§1.5.3](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-give-many-directions-same-record) · [Rocq](Edits.v#L31) · [Lean inputs](../paper/Check.lean#L212)

For a fixed question $j$, give a matching schedule and a disjoint one
the same word. The proof uses the half-life update, the integral of the
squared mass and addition of masses on disjoint supports. The coordinates
are along $U_i,U_j$ for $i$ distinct from $j$. The matching run uses only
the second coordinate. The [wave law](../APulso/HalfLife.lean) gives the
decay. Positivity of the common fresh reading is an explicit input.

The common endpoint is $(0,-R/2)$. Subtracting the two log prices cancels
the first coast and the fresh factor, leaving $3R/32$. Apply
[one_word](#one_word) to get the sharp error $3R/64$ on that scale.
On the original scale the midpoint error is
$Q_{\rm match}(1-e^{-3R/32})/2$. A final cancelling kick leaves the
two discounts, with the same ratio but a different gap.

## one_word

[§1.6.2](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-shared-word) · [Rocq](Questions.v#L10) · [Lean inputs](../paper/Check.lean#L238)

Fix one record, one word and one question. Two possible real answers
$a,b$ admit a common prediction to error $e$ exactly when $|a-b|\le 2e$.
The triangle inequality proves necessity and the midpoint gives equality.
No bound on the size of the two numbers enters this argument. A reader
may give a different answer when the question changes.

The applications to [two traces](#trace_price) and [two cuts](#helper_price)
specify their own records and questions. They use this scalar calculation
without assuming equality of the entire public histories in §1.6.1.

## zero_kick

[§1.6.9](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-remove-discount) · [Rocq](Questions.v#L58) · [Lean inputs](../paper/Check.lean#L277)

The [peak comparison](#peak_recovery) at tolerance $E$ gives
$|p-q|\le E$. Now use a third reading $pu,qv$ at the same question
with discrepancy at most $E$. Subtract $pv$ and use $0\le v\le1$ to
get $m|u-v|\le 2E$ for $0\le m\le p$. The application at the
zero kick divides only when $m>0$.

[The wave test](Edits.v#L59) in `missing_target` removes the third
comparison. Even with unit discounts and both fresh readings above
$1/2$, the two peak discrepancies alone fail to give the displayed bound.
The changed case uses the one-wave formula in §1.1.8.

## two_edges

[§1.16.1](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-helper) · [Rocq](Shear.v#L55) · [Lean inputs](../paper/Check.lean#L1063)

Take a real horizontal shear and only the three indicated vertical rows,
with their conjugates. The signed transfers $a,b$ run from row 0 to 1
and from row 1 to 2. The shear formula gives the works $-a,a-b,b$.
Production weights them by $1,2,5$ and includes the opposite sign.
Each cut keeps one sign and doubles the work because it measures
the rate of a square.

Thus $P=2a+6b=-\Phi_{12}-3\Phi_2$. Each deletion starts from
the original launch. Removing the first vertical pair costs $2a$,
removing the last costs $6b$, and deleting either the middle pair
or the shear costs the entire production. The two applications change
both the launch and what the reader sees.

## middle_price

[§1.20.2](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-measure-effect-one-deletion) · [Rocq](Shear.v#L144) · [Lean inputs](../paper/Check.lean#L1778)

Use [two_edges](#two_edges) with $a=b=1000\sigma$. The public record
contains the launch sizes and the middle gain. The equal records force
the same prediction, and the middle deletion gives opposite answers
$8000,-8000$. By [one_word](#one_word) the error must be at least $8000$,
attained by answering zero.

Including the original cut from [helper_price](#helper_price) reveals
the sign immediately. It is $-2000\sigma$. Both questions concern the
launch. Following the motion supplies additional information.

## trace_price

[§1.39.3](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-trace-tests) · [Rocq](Questions.v#L93) · [Lean inputs](../paper/Check.lean#L3495)

Take $s=\|a-b\|_0^2$. Formula (92) gives two rows of replies,
$(D_a,D_a+s)$ and $(D_b+s,D_b)$. Reverse the preferred questions
in `two_anchors` to compare minima. The larger absolute discrepancy
is $|D_a-D_b|+s$. Apply [one_word](#one_word) separately to each
question. A prediction works for both candidates at both questions
exactly when twice the tolerance covers that discrepancy.

This prices those two questions only. Exact agreement there identifies
the trace and the defect, hence the entire distance table by (92).
At positive error the unrestricted table behaves differently. When
$a\ne b$, the difference of the replies at $w=t(a-b)$ has nonzero
slope $-2\|a-b\|_0^2$ in $t$. No finite uniform error covers it.
Try the reader's [restriction on which answers are allowed](readings.md).

## join_endpoint

[§1.39.4](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-join-at-trace) · [Rocq](Return.v#L50) · [Lean inputs](../paper/Check.lean#L3507)

Use one motion on $[s,T)$, with $s<T$, and the same initial state and
force throughout. Restrict any full arc to each closed prefix. Forward
uniqueness gives agreement at its right endpoint, so the full arc
joins the motion. In reverse, agreement at $s$ gives the required start.
The option records a full arc's endpoint or certifies absence. The
assigned value of the original motion at $T$ is immaterial.

The [Lean client](Return.lean) applies the library's restriction and
uniqueness theorems. The Rocq proof takes those properties as inputs.
Its further result `named_endpoint` uses the recurring third-order
bound criterion, the trace on a join and injectivity of the rows.
A vanishing [work gap](#work_price) gives strong $L^2$ convergence.
The implication from that fact alone to a join remains open.

## helper_price

[§1.41.1](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-add-helper) · [Rocq](Shear.v#L109) · [Lean inputs](../paper/Check.lean#L3710)

In the two launches [the transfers](#two_edges) are $64h,128$.
For $h=1,2$ the singleton cut gives $-256$ at its only nonzero
landing. Keeping every landing leaves the same record. The enlarged
cut reads $-128h$. Apply [one_word](#one_word) to obtain the exact
error $64$ and midpoint $-192$. The question moves the boundary
on an unchanged launch. The [middle deletion](#middle_price)
changes the launch.

Try the reader's [third launch](readings.md). The same old record
now has to serve three possible answers.

## same_rows

[§1.42.3](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-give-every-row-same-middle-date) · [Rocq](Rows.v#L12) · [Lean inputs](../paper/Check.lean#L3895)

Use one finite list in both totals, with the same date for each occurrence
of a row on the two sides. The triangle inequality bounds the discrepancy
by the sum of the absolute row errors. In `three_totals` apply this
twice to the extra score, the signed work $-W_p(y_p,T)$ and the square
minus its limiting square. Supply the two row equations of §1.42.4.

In `three_limits` the list can change at every stage. Assume that both
absolute error sums tend to zero and that the listed limiting squares
sum to a quantity tending to $m$. Then the first two totals have limit
$d$ together, exactly when the listed energy tends to $m+d$. The estimates
for the infinite series and the identification of the trace mass remain
in the paper.

The results `different_rows` and `escapes` check the unit pulse on
two distinct lists of equal length. Every fixed positive row eventually
belongs to both lists and has value zero. Their totals still differ by
one at every stage. This is a test of the summation rule.

## work_price

[§1.42.4](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-work-gap) · [Rocq](Questions.v#L110) · [Lean inputs](../paper/Check.lean#L3910)

For each run fix an earlier date. Let $M$ be the limit of the sum of
absolute works, $N$ the sum after taking the row limits. The two
identities in §1.42.4 supply $M=2A+2D$ and $N=2A+D$ for that run.
Subtract to obtain $D=M-N$. Formula (147) gives the same number as
the limiting extra score. It is also the minimum in (92).

Use `work_loss` once per run. [The two-trace price](#trace_price)
now reads

$$
\frac{|(M_a-N_a)-(M_b-N_b)|+\|a-b\|_0^2}{2}.
$$

The hypotheses use the same defect in a run's work totals and distance
replies. This is where the passage needs the paper. Do the two
subtractions separately before taking the absolute value.

Remove finitely many rows of work from both totals of a run. The
removed sum has the same limit in either order. Hence the difference
survives, even when the two runs lose different amounts.
[`remaining_price`](Rows.v#L168) uses that equal subtraction within
each run as an input. It keeps the full traces when the removed
separation is zero. If a common set of trace coordinates is also
omitted, supply their squared separation and subtract half of it
from the price.

## different_dates

[§1.42.6](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-four-tests-at-one-row) · [Rocq](Rows.v#L144) · [Lean inputs](../paper/Check.lean#L3953)

The two dates are $3/8$ and $7/8$. Supply the agreement of the recorded
row readings there, the common coefficient of the two strips at every
single date, and one nonzero real component that changes sign between
the selected dates. The selected readings agree with those at $3/8$.
A date realizing all the selected coefficients would force that component
to equal its negative.

The trigonometric formulas provide these hypotheses in §1.42.6.
Even exact [row comparisons](#same_rows) leave open whether the assembled
field occurred. The [late bound](#matched_peak) uses one common time $t$.

## matched_peak

[§1.42.17](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-matched-threshold) · [Rocq](Return.v#L139) · [Lean inputs](../paper/Check.lean#L4043)

Choose one attained $r$ and keep it fixed. The bound is strict and must
hold at all sufficiently late times. A sequence tending to $T$ on which
the scaled rate equals the threshold already prevents a join.
The analytic equivalence between this bound and joining comes from
[the threshold theorem](../APulso/CutThreshold.lean).

Use [join_endpoint](#join_endpoint) to get attainment, then
`endpoint_test` to read it with the constant one. An attained
endpoint has a positive discount. A cancelling kick attains the
maximum possible tested value. On absence the entire extended table
is zero. Thus a positive maximum is equivalent to the bound.
[The entry at zero](#switch_off) asks the additional question
about the unforced future. Neither test asserts that every run passes.
