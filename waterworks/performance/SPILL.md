# How many times can water change halves before it spills?

Take the [fixed release](history.js) from tick 72. The hand and
hoop have stopped acting on the water. Follow all 16 accepted
sweeps to the three right-wall sends on faces 256–258 at 0.65 s.
The question concerns the recorded transfers of *passive* material.
Nothing in this calculation changes the solver or its clock.

## A polynomial with a physical order

For a unit of material at address $i$, let $a_{i,j}$ be the fraction
that reaches a selected exit after changing half exactly $j$ times.
Collect the coefficients in $P_i(z)=\sum_j a_{i,j}z^j$.
The symbol $z$ marks a crossing between the upper and lower halves.
Motion to a neighbouring column or row does not change the order.

Start at the sends. Each upper cell contributes its selected volume
divided by the water volume in that half. Everything else starts at
zero. Apply each sweep backwards, last sweep first.

* Undo the equalization. If a fraction $e$ of this donor goes to
  the other half, its reading is $(1-e)P_i+ezP_{\rm other}$.
  For the receiving half, $e=0$ in its own donor equation.
* Undo the horizontal transfer. With fractions $l,r$ sent in the
  negative and positive directions, the reading becomes
  $(1-l-r)P_i+lP_{i-s}+rP_{i+s}$ for stride $s$. Omit missing
  neighbours. All three inputs must come from the same instant.

This gives an exact finite Taylor expansion in the marker. Each
sweep contributes at most one switch. Exits read the upper half, so
upper sources have only even powers and lower sources only odd.
Evaluating at one asks about the original material. Evaluating at
zero isolates arrivals with no switches. Neither evaluation predicts
what a different rule for the water would have done.

## Where the series ends

For each source keep a bit for every possible order. Start with
bit zero on selected upper cells. Union reachable bits over
positive edges, shifting left once on a change of half. Include
a wait only when the donor retains water. This works because
physical path weights are nonnegative. No cancellation can remove
a positive path in exact arithmetic.

| Number of switches | Addresses with a positive coefficient |
| --- | --- |
| 0 through 4 | 89, 88, 89, 84, 85 |
| 5 through 8 | 80, 81, 76, 74 |
| 9 through 12 | 55, 52, 35, 8 |
| 13 through 16 | 0, 0, 0, 0 |

There are 896 positive coefficients among 626,688 positions.
At twelve switches the eight upper addresses are 11515, 11516,
11707, 11708, 11709, 11899, 11900 and 11901. The [forward
check](path.js) follows one positive product of 33 factors from
each of these to face 256. The eight chosen paths meet at address
11901 after the fourth sweep. Each path is one term of a coefficient.
Other terms can survive an edit that breaks all eight witnesses.

A [control](series_test.js) with alternating exchange direction
admits all 16 switches. At a switch fraction of $2^{-68}$, the
path weight $2^{-1088}$ rounds to zero in binary64. Its bit must
still be present. The bound of twelve belongs only to the fixed
release.

## Three ways to ask the question

[Prepare](series.js) a chronological history with at most 16 sweeps
and one final spill. The preparation checks the fractions and takes
a private copy. Restricting the final reading to one selected cell
reuses that copy. A gate that acts on dye requires a fresh history.

~~~js
import { firstSpill } from './history.js';
import { prepareSeries } from './series.js';

const trial = prepareSeries(firstSpill());
const weights = trial.reverse();
const terms = trial.masked();
const orders = trial.support();
const centre = trial.atCell(12671).reverse();
~~~

* The scalar query keeps the original [reverse calculation](../source.js)
  in its original order at every donor. Both adjacent faces read
  the provisional field. Charge the lower face index first. Keep
  computational dependencies even at a fully spent donor.
* The polynomial query can visit every address and current order
  (dense), all current orders at reachable addresses (sparse),
  or just the reachable address and order pairs (masked). They
  return identical binary64 coefficient fields. Descend through
  the orders so the previous order is still available. Two
  frontiers record the masks before and after each stage. All
  methods return all 17 fields on this release.
* The support query propagates masks independently over the full
  grid. Compare its bits with the sparse traversal, including
  orders whose amounts underflow.

The [exact check](dyadic.js) treats every captured fraction and
the rounded terminal ratios as exact binary rationals. Multiplication
by $2^{1074}$ turns every one into an integer, including subnormals.
Use one such denominator for the outlet and two for each sweep.
All 33 factors fit under the common final denominator $2^{35442}$.
The three separate exact cell queries add to the joint query at
every address and order.

On this capture the maximum relative error of any positive
coefficient is bounded by $5\cdot2^{-52}$ against that rational
calculation. All zeros match. In contrast, summing the binary64
coefficients at one need not reproduce the scalar kernel bit for
bit. A fully spent donor can leave a signed subtraction residue,
and a real positive retention can round away. The tests compare
the two computations separately. No numerical tolerance decides
which path to visit.
