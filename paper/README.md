# A pulso

[Read the paper](A-PULSO.pdf) · [Subject index](../index/) · [Edit the manuscript](A-PULSO.md) · [Inspect the statements](Check.lean)

The introduction (§0) gives three independent ways into *A pulso*.
Start at §1 for the proofs about switching off a force, §2 for the
[Freeboard](https://protonk.github.io/a-pulso/freeboard/) pool and
the [headless Waterworks experiments](../waterworks/), or §3 for
practical verification and replication. The sources
are in §4. Toromi supplies the external theory used in §1.
Sections 4.1–6 give precedents, comparisons and credits for the
experiments. Sections 1.28.11–14 exclude an unforced past for a
particular family of fields. The [extension to all finite supports](../docs/finite-silence.md)
in §4.3 uses an additional classification by Kishimoto and Yoneda.

The [current abstract](A-PULSO.md) gives the [continuation criterion](../APulso/CutMatched.lean)
of §1.42.17. [BRASS-RING.md](BRASS-RING.md) is the abstract we want to
earn. The step from a test for a given motion to a proof that every
motion passes it remains open.

How smooth is a motion that lasts forever? In §1.28.3 every Fourier
coefficient of a shear is entire in time. At the initial date the
velocity fails the third time derivative test. With smooth initial
data and jointly smooth projected forcing, the same step gives all mixed
derivatives of velocity and pressure on any attained closed interval.
[Lean checks the equivalence](../APulso/SmoothArrival.lean) in the
paper’s state representation. The physical solution side asks for
the [periodic pair](../APulso/SmoothArc.lean) alone. We recover the
arc from its equations.
The [comparison with Clay’s periodic problem](../docs/smooth.md)
restores the physical units, the mean and the gradient part of the
force by hand. The [Lean exercise](onboarding/Smooth.lean)
checks a force whose derivative fails to decay and shows what survives
when the prescribed force changes from the horizon onward.

The first page of §1 is a map. Each subsequent page contains one
proof step or two consecutive steps best read together. The PDF bookmarks
and blue section numbers lead to individual steps, even on a shared
page. Search [Check.lean](Check.lean) for the same number
or title. For instance, §1.9.18 leads to the speed bounds for the two
lights. Where a single formal proof spans several steps, comments point
to the relevant parts of the proof.

In a footnote the blue section numbers lead to other questions.
Try starting on [§1.41.1](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-add-helper)
with two launches that give the same answer at every destination.
What changes when the cut takes in one more row?
Each **Proof** link opens an entry in [Connections](../connections/),
with a Rocq calculation and the inputs it needs from the article.
The main argument stands on its own. The [reader trials](../connections/readings.md)
describe four walks and what happened when the readers changed a premise.

The [reading workshop](onboarding/) has independent entrances at
[the two clocks](onboarding/clocks.md), [the fourteenth card](onboarding/ace.md)
and [the pool](onboarding/pool.md).
Take a proof step at a time or stop before a Freeboard measurement
and make a prediction. Later exercises ask you to
[recover a particle movie](onboarding/history.md) and
[change which tests are available](onboarding/centre.md) or
[erase a Fourier pair](onboarding/removal.md).
For a sitting with fresh readers see [the host's guide](onboarding/workshop.md).

For manuscript revisions follow the [editorial plan](PLAN.md#how-to-close-a-section).

## Give a class a different order

[The map](steps.psv) names passages independently of their printed numbers.
From the repository root try

~~~sh
python3 -B paper/addresses.py --read trace_price one_word helper_price two_edges middle_price one_word
python3 -B paper/addresses.py --lean shared-word 1.6.3
~~~

The first walk returns to the question of a shared answer after a shear
experiment. The second shows the Lean inputs for two consecutive steps.
Each stop accepts a permanent name, a note name or a current section number.
With no stops the command lists the whole book. A teaching order can reuse a
step without saying that one result depends on another. A step without a
listed Lean input can still contain a calculation for the reader.

Keep a passage's ID when editing its title in both the map and manuscript.
Decide which claim retains the address before splitting a step. A PDF viewer
that ignores named destinations can still use the visible section number.

## Use the library

After `import APulso`, use the following names with the `APulso.`
prefix or with `open APulso`. The [importing client](Check.lean)
prints the full hypotheses. In the comparison estimates the state
type is `Toromi.SuccessorProcedure.State`, the inverse-length norm
$W_{-1}$ is `Toromi.GlobalControl.minusOne` and the fresh $G$ is
`Toromi.Lifetime.observable`.

| Starting question | First declaration | What it gives |
| --- | --- | --- |
| Did the forced run reach $H$? | [`forcedEndpoint_eq_none_iff`](../APulso/ForcedValue.lean) | On $s\le H$, a missing endpoint is equivalent to absence of a forced arc with the given start. `forcedEndpoint_isSome_iff` detects arrival with the constant one. |
| Can the coast from there last forever? | `forcedSwitchOff_pos_iff` | The positive test with $G$ requires both arrival and a global future. |
| I have a positive $G$. Can I use the row equations? | [`live_of_pos`](../APulso/CoastLifetime.lean) | For $t\ge0$ use `Arc.of_coast (live_of_pos h ht)`. From `flow.limit v = none` use `live_of_limit_none`. The two results `SlowMode.global_iff_observable_pos` and `SlowMode.global_iff_limit_none` convert between all three forms. |
| Where does the edited run go? | [`Arc.replay_compare`](../APulso/Intrinsic.lean) | One kick, the original force on its suffix, one attained replay and the comparison at every intermediate date. `Arc.response` gives the disturbance itself. |
| Can I use the pool calculations? | [`import Freeboard`](../examples/Freeboard.lean) | `Freeboard.coast` starts from the two velocities and seconds. The [station guide](../examples/Water/README.md#start-from-the-red-bead) gives an importing example. |

For a planar velocity use `Planar.live`. The finite shear launches
in §1.14 and the phase data in §1.13 have `Interference.Launch.live`
and `Phase.live`. Each supplies a single date for `Arc.of_coast`.

Three results called `reached_iff` test arrival under their respective
hypotheses. [`Release.reached_iff`](../APulso/EarlyRelease.lean) starts
at zero and tests one early release.
[`HeatCredit.reached_iff`](../APulso/HeatExcess.lean) bounds the charge
after choosing permitted lists on every attained prefix.
[`OutputMass.reached_iff`](../APulso/OutputMass.lean) bounds the size
of the nonlinear outputs after cancellation. For a sufficient condition
using just the initial state and the prescribed force, start with
[`forced_of_budget`](../APulso/ForceBudget.lean).

### Choose a date at each row

[SeparateDates.lean](onboarding/SeparateDates.lean) uses the same
operation twice. In §1.28.9 each row may choose its own point of the
short restart. In §1.42.5 each row may choose its own date between $t$
and $T$ when we bound the error in replacing the late gain by the overlap.
Move just one nonzero entry of the signed list to a sufficiently late
date and the total changes. Two changes can compensate exactly.
The fourth example uses a common date to recover the factor $1/2$.
The last recovers the limit of the separate scores from the energy
of the assembled rows. A common velocity need never have existed
with those coefficients. In the [lab checkout](#older-calculations),
run `python3 -B examples/separate_dates.py`
to [compare the two strips](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/separate_dates.py) in §1.42.6.
The script sums the projected products again on the assembled
field. Even its nonlinear work agrees with the original cut.

| Import just this module | Start with this result |
| --- | --- |
| [`APulso.RowSupremum`](../APulso/RowSupremum.lean) | `RowSupremum.bound` takes a summable envelope. Apply `.select` to the result with any function from rows to dates. |
| [`APulso.SignedOverlap`](../APulso/SignedOverlap.lean) | `SignedOverlap.hasSum_abs_sub` gives the exact remainder for two summable real lists. `tendsto_overlap_zero` needs summability only for the fixed list. |
| [`APulso.SpatialCoast`](../APulso/SpatialCoast.lean) | `TimeContinuation.weighted_restart` gives both orders of summation and supremum. For just the endpoint use `coast_exponential` with a positive attained date. |
| [`APulso.CutRemainder`](../APulso/CutRemainder.lean) | `CutFlow.extra_eq_totalAbs_sub_overlap` gives the score. Use `extra_limit_of_totalAbs h hr (totalAbs_limit h)` for (147). |
| [`APulso.CutOverlapRate`](../APulso/CutOverlapRate.lean) | `CutFlow.workOverlap_uniform` keeps the earlier start fixed and proves a linear bound on the sum of the separate supremum errors. |
| [`APulso.BalancedDates`](../APulso/BalancedDates.lean) | `BalancedDates.compensate` takes continuous rows and equal totals at two dates. It needs no equation for the motion. |
| [`APulso.CutSelection`](../APulso/CutSelection.lean) | `CutFlow.outWork_compensate` applies this to a run. `CutFlow.selectedExtra_iff_energy` allows a separate choice in each row and takes eventual summability of the squares. |

The first two modules import only Mathlib. The worked examples use the
two applications. Run `lake env lean -DwarningAsError=true paper/onboarding/SeparateDates.lean`
from the repository root after building the library.

## Read the argument

The first question concerns the future available at an attained state.
The next question changes one earlier intervention and keeps the force
on its original clock. In §1.5 the observer loses the history
before learning which intervention will change. In §1.8 the observer
can ask for derivatives at a single instant. On the first $m+1$ odd modes
the value and the first $m$ derivatives at any positive instant suffice.
The limiting amplitude $L$ saves one derivative if supplied. The scale
calculation concerns the separate task of prescribing responses at $L=0$.

§1.9 follows the original crest and trough through a common push.
At switch-off their blue vertical speeds are strictly below $-1$ and
above $1$, respectively. `Thread.markers` checks the two speeds.
`Thread.marked_window` keeps the strict bounds on both sides of
switch-off. `Thread.height_mirror` relates the heights of the two
marked particles throughout the replay.

§1.9.19 begins a separate experiment. The sign-changing profile
and late release in `Erase.two_pulses` give equal velocities and a
prescribed difference in heights. Start with the fields of
[`Separation`](../APulso/EraseReturn.lean) for the full statement.

§1.10 starts from the reflection in §1.9.11 and asks what a movie
of **speeds** leaves undetermined. For arbitrary placements of the
particles at the push, an entire function can be missing. Follow
the blue particles from their original diagonal and only one number
is missing. §§1.10.4–7 change that number without changing any
subsequent velocity and test two ways of measuring it. This question
allows the drive before the push to vary. §§1.10.8–9 choose
the best single marker when we know a bound on that number.

§1.11 asks whether we can play an exact recording back to the
fluid after a kick. Read §§1.11.4–5 together for the first transfer
out and back. §§1.11.6–7 give a comparison at **every** positive
time, even after the rows that carried the response might have
disappeared. Section 1.11.9 shows why beating the recording
can still leave us below the initial amplitude. The larger shear
of §§1.11.9–11 shows that the original wave can exceed
its opening amplitude with no further input. In `APulso.Trip`,
`live_vs_recorded` compares the two experiments and `amplification`
gives the finite gain. Neither theorem truncates the dynamics.

§1.12 recovers the unforced lifetime reading from runs in which
the force stays on. Read §1.12.1 for the experiment and §1.12.8 for
the criterion. Fix the force and the accuracy first. The same
acceleration then works for every initial state, clock and stable test.
Section 1.12.9 returns
to the original force pattern, allowing an affine part of the
pressure. The [scope note](../docs/acceleration.md) explains which
parts of the smooth periodic problem remain outside these statements.

§1.13 asks what a row does while receiving a transfer.
To erase the Fourier pair $\pm k$, use `Brocot.omitRows (Brocot.Rows.pair k) u`.
Use `Brocot.keepRows` to keep just those rows. With positive work at
$k$, [`Brocot.single_row_difference`](../APulso/EraseFourierPair.lean)
gives one occupied surviving row, the initial comparison of rates
and the strict comparison throughout a short attained interval.
Both squared amplitudes could still decrease.

`Erase.pair` is the pair of pulses in §1.9. The two masks also have
different jobs. `Interference.Launch.mask` deletes rows from the launch.
`MaskedCoast.mask` selects transported inputs in the sum at one output
and leaves the velocity unchanged.

In §1.13.2
compare the opening derivatives of velocity and squared amplitude
in the same empty row. In §§1.13.3–5 distinguish one interval for
all transfers from an interval of growth for a finite list of rows.
§1.13.6 begins a conditional argument. If an unforced coast has a
finite maximal endpoint, choose the instant before the observer
chooses the list. The removed pair can depend on the list.

§1.14 moves one pair in the direction of the equation. Try the
question at the end of §1.14.3 before reading the two signs on the
next page. Then compare the orders of choice in §§1.13.6 and 1.14.5.
The latter lets the observer know the recipient before choosing
which rates to watch. In §1.14.8 the observer is left out of one
calculation and restored for the measurement.

§1.15 asks what must shrink when the squared slope rises. At the
launch in §1.15.2 the only growing pair gets all its help from
shrinking pairs. Now choose an earlier date in a coast with a
hypothetical finite endpoint. In §1.15.5 follow the rows giving
up work. In §§1.15.6–9 follow the pairs helping a given growing
row. What would it take to identify a member of both groups?

§1.16 asks whether the groups must meet even if we name no one.
In §1.16.1 change only the first of three rows. The last gets the
same help either way. Compare the totals in §1.16.2, then look at
an empty row in §1.16.4. [Two assignments on the same eight
rows](../docs/transfer-conventions.md) explains why the gross work
can change while the signed test stays put. The remaining steps ask what it would
cost to avoid direct help on the way to a finite stop.

§1.17 leaves a little motion in that row. Try turning the two
outer coefficients in §1.17.4. The recipient grows in either case.
In §1.17.5 follow its entire velocity, then ask whether any donor
is helping it. In §1.17.9 choose three answers, yes, no, yes.
How many launches do you need to see those answers in order?
Follow §1.17.10 from the last date to the first. In §1.17.11
the necessary condition for losing help applies to any coast.

§1.18 fixes a stock allowance. In §1.18.2 look for the sign
the observations force and the sign they leave open. Then put down
a date and ask where the effect is zero. Compare the order of choice
in §§1.18.4–5. The two escapes in §1.18.6 preserve the whole velocity
history of the recipient.

§1.19 counts the dates of balance over the whole coast. For the
obstruction at launch read §§1.19.4–6. For the obstruction at late
dates follow the term with a fixed sign in §1.19.10. Then compare
the two things we may hold fixed in §§1.19.12–13. The three-row calculation
in §§1.19.15–17 tests which readings a single launch can supply.
§§1.19.18–20 follow the products into the future. In §§1.19.21–30,
try to distinguish a unit centre from an empty centre. Why should
one such test say anything about the other rows? Cover one block
of a real Gram matrix in §1.19.25. Section 1.19.27 gives a linear
reading with exact recovery. On bounded lists its square-root
error bound is sharp. We choose that reading. The successive
derivatives in §1.19.29 must be tested separately. The
[nine-row](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/nine_rows.md) and
[eleven-row](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/eleven_rows.md) calculations test particular
observation counts outside the kernel.

In §§1.19.31–36 hold the entire record fixed. How many different
tables could have produced it? The [width-five calculation](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/one_record.md)
finds at most two for 37 readings. It explains where the four
lists in §1.19.34 come from. The modular calculations and the lifting
argument that supplies the permutations are outside Lean. The kernel
checks what follows from the specified inputs. At 31 readings
[three tables](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/three_at_31.py) can still agree.

In §§1.19.37–42 keep the disagreements between launches. What can
be recovered with the common record in hand? What if we lose it?
Try [two triples](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/placements.py) which keep the same
comparisons even while one loses its empty centre. The width-five
rank tests and numerical instances are in [one record](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/one_record.md).
The general implications and the comparison at all dates are in Lean.

In §§1.19.43–45 give every launch the same velocity increment.
[One kick](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/one_record.md#one-velocity-increment-for-everyone)
distinguishes preserving each label's own readings from requiring
one record across every label. In §§1.19.46–48 change the phase of
a second horizontal wave. A common kick can change the individual
readings while leaving all comparisons fixed forever, or change
the comparisons immediately. Both horizontal waves evolve.

In §§1.19.49–53 start the revealing wave at zero. The motion
creates it. Which part of the change in a comparison can be traced
to that wave? At a later date two readings of one horizontal motion
decide whether the change is still visible. [Two ways of removing
the wave](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/relay.md) test the limits of the calculation.

In §1.19.54 the wave starts present. What does knowing its whole
future tell us about the rate at which two readings draw apart?
Keep the wave and reverse the sign of one vertical input.

In §1.20 remove one Fourier pair and compare the two values of
production. Why do the neighbours disclose the change first?
§1.20.5 separates the two readings at every key. For the role of
the earlier motion read §§1.20.7–10. Two identical shear histories
give opposite effects on production. In §§1.20.11–16 a row that
ever grew cannot spend an interval doing zero work. §1.20.17 uses
this fact to choose a tolerance after the date and scales but before
the list of rows to exclude.

How recently did the selected row do positive work? The question
comes from [Red Sky's comparison of two dates](https://github.com/Protonk/redsky/blob/9f442ff8cc9b522eb7ae4e170d2f1145457f431d/docs/work-window.md).
§§1.20.18–20 derive the comparison here. Taking the last crossing
of a positive level keeps the squared amplitude above half its
final value from the work event to the visit. A second bound uses
the earlier squared slope. It gives a window of order $1/N$ under
the stated extra hypothesis. Whether that window is always available
at a hypothetical finite stop remains open.

In §1.21 keep the horizon fixed and move the date when we switch
off the force. `Release.discount u H s` (also called `Release.reading`)
is $D_s$, the discount on the remaining coast. Its fourth root on
an attained coast is `Release.weight`. The fresh $G$ is
`Toromi.Lifetime.observable (u s)` and is bounded by $D_s$. In §1.21.4 see how much action a surviving coast
must spend **by the horizon** if the forced run misses it. In
§1.21.5 one early switch can certify forced arrival. In §1.21.6
compare two switches over the same remaining time. In §§1.21.7–8
read each coast with half the time left, then a quarter. Which
limits agree with both readings? Could every earlier coast be
global and the forced run still stop? The
[three follow-up questions](../docs/early-release.md) start here.

In §1.22 subtract the half-turn translate from a motion.
Every even vertical row disappears in the subtraction. Which of
them do we need to compute the next difference? Try §1.22.5 at
the first odd level with shear coefficient $1/4$. Set the two
adjacent even values to one and all odd values to zero. The first
rate vanishes and the second is one. Change just the third level
to $-16$ and check the second rate again.

The same finite stretch of equal even rows gives the sharp
logarithmic cost in §1.22.3. Section 1.22.6 puts it inside an
unforced motion. Section 1.22.7 pays for a second derivative
and removes the dependence on the cutoff. These are prices for
recovering rows at one point. The sum along a forced history
in §1.21.6 is still open. In §§1.22.8–9 compare a shared cosine
with a shared sign. The [earlier pulse experiments](../docs/endings.md)
use the opposite rotation on odd rows.

In §1.23 leave $a_3=-16$ in place. Try $640$,
$641$ and $642$ at $a_4$ and compute the third derivative of
$a_1$. The ratios of the values needed to keep cancelling are
finite continued fractions. The product grows like two factorials
times a power of the reciprocal shear. The relative error in the
last subtraction has its own formula in §1.23.5.

For a higher target row, several lower values can cancel one
another. Sections 1.23.7–11 show why a bounded line still has
to give way at a finite order unless every row is zero. Compare
the quantifiers in §§1.23.12–13. Keep one motion fixed, then
keep only the lower values at one point fixed. In both cases
the result applies to a difference of lines with common shear
and common vertical input. An input left in the equation can
change the answer.

In §1.24 charge a row for leaving zero and returning. Keep
the incoming transfer at both ends, even when the row itself
vanishes there. Compare §§1.24.3–4 with the same action bound
and a fixed nonzero low row. Can the row that turns move?

Sections 1.24.5–7 follow the two factors of an ordered product
in three dimensions. At a common decay rate two nonzero products
can cancel throughout an unforced arc. Change the second sine
coefficient. Can they both exceed the magnitude left by heat?

Section 1.25 tests arrival on the forced motion itself. Compare
each pair of row lengths with what heat would have left of their
product one half-life ago. Add before taking the positive part.
How many whole decay rates can be dropped from each row's
calculation? In §1.25.5 choose a single finite set of keys before
any of the omissions.

Now choose one rate independently at every **output**. The blocks
of §1.25.6 let this choice take almost the whole square at one
instant. What changes when we follow the motion? In §§1.25.7–11
keep the choice made at the later date while integrating over
earlier dates. The circles in two dimensions control how often
the same rows can contribute.

In §1.25.12 recover the sum of the two orders of a pair before
pressure projection. Try equal lengths. In §§1.25.13–14 ask how
much excess a missed horizon would require even after dropping
the pairs that cancel this way and removing the direct contribution
of the force. The velocity in the test stays on the forced motion.

Sections 1.25.15–16 use an integer determinant to treat small
transporting factors. Then §1.25.17 compares each pair's projected
sum with its own heat history. The rates dropped per output now
stay fixed on the prefix. Check both directions in §§1.25.18–19.
In §1.25.20 try adding different pairs of one rate before taking
the length. What information disappears?

Section 1.26 asks which cancellations the same rows can support
simultaneously. Try the three requests in §1.26.1. In §1.26.2
minimize the squared separation over **all** active pairs at one
state. Follow the two routes in §1.26.5, then see what the
opposite key adds. The four-key example in §1.26.7 tests that
last premise.

Section 1.27 sums the vectors at each output before taking a
length. Follow the heat rate of the output in §§1.27.1–3 and the
product rate of the inputs in §1.27.4. If a horizon is missed,
§1.27.6 requires many distinct rates at many outputs on the
same interval. In §1.27.7 even the choice of rates removed at
an earlier date can depend on the later one.

Section 1.28 gives a smooth circular field with an active pair
and exact cancellation at every output under every polynomial
weight in the product rate. In §1.28.4 the nonlinear term on
the coast vanishes to every order at release. Try predicting
its future from those derivatives. Sections 1.28.6–9 give
a finite bound on the common order when the state has an
exponential bound in the lengths of its wave vectors.
The [continuous rows](../APulso/RowSupremumExample.lean) in §1.28.9
have uniformly small tails even though their separate maxima have
divergent sum. The example tests the two orders on general lists.

For the regularity proof at §1.28.3 start from
[`smooth_arrival_iff`](../APulso/SmoothArrival.lean). Both hypotheses
on differentiability refer to fields in physical coordinates. See
[the translation argument](../APulso/ModeShift.lean) for the passage
to Fourier bounds. In the [unforced corollary](../APulso/UnforcedPair.lean),
one velocity and its canonical pressure serve every finite horizon.
No theorem here supplies positivity of $G$ for arbitrary data.

For §1.28.10 the [two ordered inputs](../APulso/ZeroInputCoast.lean)
are indexed by the **transported** keys. In the [edge calculation](../docs/finite-silence.md#the-two-products-at-an-empty-key)
the transporters are $p,q$, so the indices at output $k$ are $k-p,k-q$.
The distinction matters when deciding which term has the larger rate.
All nonlinear outputs must vanish together at the chosen date.
The individual products may be nonzero.

In §§1.28.11–14 fix the two ends $p,q$ of a polygon edge and read the
first possible derivative along the whole next level. Try comparing
`EdgeIteration.lifted_first` with `EdgeIteration.iter_eval`. The first
sees one key. The second finds a factorial in a signed sum. Use
`EdgeIteration.alternating_sum` when there is a vanishing factor to
restore. The [disc estimate](../APulso/EdgeDisc.lean) takes any index
type and a bound on the shifts in one equation. The contradiction
[Control.no_edge](../APulso/EdgeObstruction.lean) needs only the even
levels. The initial polynomial, the actual derivatives and the common
complex disc enter as hypotheses. The last question about the
exponential in place of the polynomial is open here.

In §1.29.2 reflect one pair through its output. Each reflected
input can fail to be periodic while their product returns.
Holding the two lengths gives a sharper test than holding
their sum. In §1.29.5 a single dilation distinguishes all
the length splits needed in (28). Follow the signs in
§1.29.6 and then the actual coast in §1.29.7.

Section 1.29.8 counts the missing reflections at any represented
rate. Try the exception in §1.29.9. On the five sheets in
§1.29.11 compare a single disc with five copies at one fifth
amplitude. Their averages agree throughout the smooth past
of §1.29.17. Equation (29) gives the missing term exactly.
For the converse in §1.29.13 try the unit ball. The first
derivative of a two-wave coast already exposes its mixed term.

In §1.30.1 fix an output. Which inputs can a translation
distinguish while leaving that output alone? Section 1.30.2
uses finite averages to detect an active pair on an actual
three-dimensional coast. Then return to the forced run.
Compare the logarithm in the sum after (32) with the one
supplied by the motion in (33). If the run misses its horizon,
try deleting the lists in (35) on the interval of §1.30.8.

In §1.31.1 keep an arbitrary set of inputs fixed throughout a
coast. Compare the least number of deletions at one date with
the number needed throughout the coast in (38). The example
in §§1.31.5–8 has independent contributions at many outputs
sharing one shear. Compare its cancellation tests with (39).
The exponential prices in §1.31.4 come from
[*One Bit Is All You Need*, §5](https://github.com/Protonk/underhand/blob/c69eaa2eb7c180082600a93f8e328518caab34f1/paper/one-bit-is-all-you-need-and-you-aint-got-it.md#5-what-date-have-we-found).

In §1.32 follow a contribution back through the same forced run.
At a branching, follow both inputs. At a relay, follow one.
Try dropping the relay from (45) and find the factor in (46)
that changes. Compare the two uses of that factor in §§1.32.8
and 1.32.11. Equation (52) gives a simultaneous requirement
on a missed horizon. The [discussion](../docs/who-supplies-both.md)
describes the attempted stronger rule and how the teams tested it.

In §1.33 each receiving row has its own last stage. Compare the
two arrays in (55) at the same stage, including just after the
input row has stopped. Then try to use a long list of old names
at a short output. Equation (58) explains why the list can still
be affordable. The [gambler's two counts](../docs/who-supplies-both.md#what-to-subtract-before-stopping)
suggested the subtraction. The finite family in §1.33.12 works
on one interval for every forbidden list of the prescribed weight.

Compare this with §1.33.13. Using fresh inputs everywhere can
leave almost none of the required sum. At an input, try changing
the output it serves from one date to the next. Equation (64)
still bounds what can reach all the receiving rows together.
The [discussion of repeated inputs](../docs/who-supplies-both.md#how-often-must-an-input-be-used)
explains the two different allowances in this experiment.

To check the order of choices, read
[`RelayApplication.switching`](../APulso/RelayApplication.lean)
from the outside in. Start at any attained prefix of a run missing
its horizon. Choose a positive depth and a tolerance. Lean supplies
a late start, a nonempty open interval and one finite family for
that interval. At each date remove any allowed list and count each
surviving input just once. Their total receipt is strictly positive.
Even if each input changes the output it serves at every earlier
date, the fraction supplied stays below the tolerance. The more
general `window` uses a bound on the integrals of $UEY$ over attained
prefixes.

There is a shorter route through §§1.33.3–7 in Lean. At each step
take $z_{j+1}=\min(x,\mathcal K z_j)$, keeping the same $z_0=x$.
Where the minimum takes $x$, the positive part of $h_{j+1}-z_{j+1}$
is zero. Elsewhere the two terms in (55) cancel as before. Take
$V_m$ to be the maximum of zero and the first $m$ weighted iterates
$32^j z_j$, starting at $j=1$. Then $V_m\le32\mathcal K(x+V_m)$.
For fixed $m$ these rows are bounded by $32^m x$ on the attained
prefix. This justifies exhaustion before deriving bounds independent
of $m$. See [the comparison](../APulso/RelayClip.lean) and
[the induction](../APulso/RelayDepth.lean).

To keep the forests of §1.33.1 on this same interval, start with
[`RelayTogether.switching`](../APulso/RelayTogether.lean). Specify
$N$ and a lower bound for $M$. Lean can increase $M$ to pay for the
names chosen along all the histories. It takes the current allowance
to be $(A+3N)(1+X)$ so that it can reserve all three names for each
root before constructing any history. A forest avoids one fixed
list of weight at most $A$. Its earlier dates and ranks are fixed
as the receiving date moves. The proof says nothing about the
share of the sum carried by that particular forest.

For the total loss in §1.33.17 see `RelayDeletion.current`.
Count each pair lost to a forbidden output at **both** of its inputs.
The same factor of two occurs in the sum before deletion, so the
fraction lost here is at most $2A/K$. Forbidden inputs cost at most
another $2A/K$, giving $4A/K$ in all.

For §1.34 start with [`Squares.application`](../APulso/Squares.lean).
Give it a missed horizon and an attained prefix. Choose the mark
threshold $D$ and error $\varepsilon$ before the interval. Set $L$
to `(Squares.scale D α ε)^4` or larger. After a permitted deletion
the same label choice `SquarePacking.pack J D` works at every date
where the list is allowed. The fields of `Squares.Return` give (59),
(65), the shorter inputs' mass and (68). If you already have (59),
use `Squares.share` for **any** maximal packing. To compare with an
earlier state choose the list with `SquareChange.changed` first.

The proof of §1.34.6 in [`SquareLargest.squared`](../APulso/SquareLargest.lean)
uses a finite induction. For the partial sum $f$ on partners and
the next size $T$, it keeps $\sum f^2+2(\sum f)^2/T$ below six times
the sum of squared row norms used so far. This gives the same
uniform estimate as summing the geometric kernel in the paper.
The [three coasts](../APulso/SquareExample.lean) are independent
of the miss hypothesis. Start at `SquareExample.table`. For an
arbitrary real right derivative $d$ use `SquareExample.every_rate d`.
Its `.opening` and `.rate` fields keep the four contributions with
the derivative on the same global solution. `SquareExample.opposite_norm`
compares opposite derivatives with identical lengths at every key.

For §1.35 start with [`SquareRemainder.log_rate`](../APulso/SquareRemainder.lean).
`Away` says the added field vanishes at every participating key.
`response_append` shows how the second operation depends on the first band.

The [line equation](../APulso/ShearBandRows.lean) uses all signed shear
indices. `ShearBand.start_law` applies it to the actual coast from a finite
vertical launch. `Rows.low_injective` takes agreement of the high rows at
launch and the low rows at the terminal date.

For the [square with an arbitrary rate](../APulso/ShearPrescriptionRate.lean)
use `ShearBand.every_rate`. It takes a fixed shear with infinite support
and prescribes the vertical coefficients in a finite band, subject to
the common value at the vertices. This result alone places no bound
on the launch cost. The manuscript scales two launches on each line
to respect one common bound.

For §1.36 use [`QuarterStability`](../APulso/QuarterStability.lean).
`attainment` compares fourth roots for the constant test, `switching`
for the observable and `fresh` for a coast alone. The [uniform
radius](../APulso/SquareSafety.lean) applies at every date with the same
third moment bound. It assumes a global coast from the given start.

For §1.37 start with [`SquareWindow.application`](../APulso/SquareWindow.lean).
The hypothesis `forcedEndpoint … = none` concerns attainment alone. Expand
`Window` and [`SquarePrice.Applies`](../APulso/SquarePriceInterval.lean).
The original graph is fixed before deletion. The rival's cap is tested
on the surviving contributions. Use an edge of maximum length in a
square to compare the right log rates. The formal parameter `ε` here
is the paper's per-edge tolerance $\tau$ and `ρ` is the allowed loss
in (65). The theorem gives no lower bound on the length of the interval.

For the last two steps use [`SquareFlip.additive`](../APulso/SquareFlipSum.lean)
for the common change on all participating rows. [`SquareFlip.extremes`](../APulso/SquareVariation.lean)
makes two choices of signs for one square. The absolute sum (80) is
bounded by the same diameter that controls a single change. Both
conclusions are included in `SquareWindow.application`. To test whether
opposite signs are possible, `Diameter.polynomial` gives a necessary
condition using the finite preparation alone.

For §1.38 start with [`ResidueNow.threshold`](../APulso/ResidueNow.lean).
The test `Branches` counts children within the chosen part `J` of the
graph. The local comparisons and the sum on the right still use all
of `G`. In `ResidueTree.Sparse` the bound must hold through every
finite depth, including when the ambient set of keys is infinite.

For (84), [`ResidueBridge.charge`](../APulso/ResidueBridge.lean) works
with any family of selections satisfying [`ResidueReceipt.Bound`](../APulso/ResidueReceipt.lean).
`linear_bound` supplies that hypothesis from (83). The order test in
[`ResidueMask.thin`](../APulso/ResidueMask.lean) uses the original set at
each earlier output. [`ResidueEarlier.linear`](../APulso/ResidueEarlier.lean)
returns (85) with both orders of each surviving pair.

Use [`ResidueWindow.application`](../APulso/ResidueWindow.lean) for the
combined statement on a miss. `SquareWindow.application_at` prescribes
the attained start and the tolerance for (43). The number of levels
is `n` in `ResidueWindow`, distinct from the packing threshold `D`.
[`ResidueMotion.Both`](../APulso/ResidueMotion.lean) puts (85) on all
of `J` and (86) on the part branching within `J`. Its exponent `a`
is 1 unconditionally and 2 under (87).

For the stronger result start with [`ResidueReturns.application`](../APulso/ResidueReturns.lean).
Here `M` can be chosen after the bases and the required number of
levels, before the depth. [`ResidueHistory.step`](../APulso/ResidueHistory.lean)
gives continuations at every passing date. In [`ResidueItinerary.Choices`](../APulso/ResidueItinerary.lean)
the three natural numbers after `M` count the requested moves, the
remaining depth and the current stage. A relay lowers the stage and
can keep the depth. Only the first number drops at every move.

For §1.39 start with [the first missed date](../APulso/TerminalFirst.lean).
`TerminalRows.Run` uses only closed prefixes short of that date.
Every row has an exact limit. [Joining at a proposed state](../APulso/TerminalJoin.lean)
tests both the rows and a recurring bound on the third-order norm.

In §1.39.5–9 keep the [dates](../APulso/TerminalDates.lean)
separate from the [choices within each pair](../APulso/TerminalList.lean).
The dates work for all the choices. The trace supplies the cancellations.
[`TerminalComparison.first`](../APulso/TerminalComparison.lean)
applies this to a missed request. Open the scope
`APulso.TerminalPartner` for the real inner product on the complex Fourier space.

[§1.39.10](../APulso/TerminalSelection.lean) removes the distance
to the end from the selection rule. `Pass` takes the current array,
earlier directions and a place number. `towards` recovers the approach
to the cut from successful tests.

For §1.40 start with [the row identity](../APulso/LineMotion.lean)
and [the bound on peaks](../APulso/LinePeak.lean). In (107) one
summable list works for all the dates and all the keys.
`LineScale.Envelope.assemble` even allows a different date at each key.

[The two orders](../APulso/LineDefect.lean) give (112) with
one late interval for every output. For the converse question see
[what a discrepancy requires](../APulso/LineDemand.lean).
`LineDemand.discrepancy` uses the direction of that very discrepancy.
`Supply.many` gives the common band in §1.40.9.

For the continued fraction in §1.40.11 see
[`LinePath.fraction`](../APulso/LineSine.lean).
[`LinePath.consecutive`](../APulso/LineEnds.lean) applies the finite
calculation on the motion. The common band contains the upper ends
of runs. Their other vertices can lie outside it.

For [§1.40.18](../APulso/LineBoth.lean) start with
`LineWork.both`. A positive gap suffices even if every fixed
nonlinear output settles. [`Side.survives`](../APulso/LineKeep.lean)
allows each occupied row to choose its own deletion in (124).
All comparisons here concern attained dates before the cut.

For §1.41 compare [the two launches](../APulso/CutRelay.lean)
using `CutFlow.insert_helper`. The sign in (125) is outward.
[`CutFlow.restart`](../APulso/CutLimit.lean) exhausts finite cuts
after fixing the start, whereas `CutFlow.at_state` exhausts them at
one date. `CutFlow.rows` takes the absolute value after integration.

For (128)–(132) read [the distance bound](../APulso/CutReach.lean)
and [the iteration](../APulso/CutRepeat.lean) together.
`CutFlow.repeated` allows an arbitrary finite seed and a fixed
positive multiplier. For the change when the start varies see
`CutFlow.late_start`.

For (133) [`CutFlow.third`](../APulso/CutThird.lean) locates the
transporter. In (134) use the full layers again.
[`CutFlow.middle_identity`](../APulso/CutMiddle.lean) holds before
taking a limit.

For the join test compare [net gains](../APulso/CutGain.lean)
and [net losses](../APulso/CutLoss.lean). Both take their signs
after time integration. [`CutFlow.criterion`](../APulso/CutJoin.lean)
needs one power of the length. In [the doubling test](../APulso/CutTest.lean)
`changeAt u r T n` uses radii `n+1` and `2*(n+1)`, beginning at 1.
Its inputs do not include a gap or a terminal state.

§1.41.13–15 uses [a table of numbers](../APulso/CutChain.lean).
`CutChain` and `CutLeak` have their own row labels. Their
prices test (141). Neither table supplies an arc.

In §1.41.16–18 the [heat tail](../APulso/CutRadius.lean)
includes equality at the cutoff. Read
[`CutFlow.hot_bound`](../APulso/CutRadialCost.lean) with
[`CutFlow.radial_bound`](../APulso/CutRadialFlow.lean).
`CutFlow.radial_excess` gives (145) for every strict lower
threshold. The last question about the matching upper bound is open.

In §1.42 [deal a suit](https://protonk.github.io/a-pulso/ace/)
or take the [four exercises](onboarding/ace.md).
The [deck](../site/ace/deck.js) has 52 cards. Each suit shares
one set of rules, formalized for one suit in [Ace](../APulso/Ace.lean).
A rank is recovered modulo thirteen. Consecutive positions are
tested on the lift. Run `node examples/freeboard/ace.mjs` to
check both placements on all 8,192 subsets against the criterion
that each card must lie in a consecutive triple.

For the flow start with [the three dates](../APulso/CutThree.lean).
`CutFlow.peak u r t b` uses the actual row at each of three
attained dates. For a closing date at the horizon use
`CutFlow.peakEnd` instead. It uses the row limits even if no
state is attained there. The sign of `out` on a singleton is
the opposite of the paper's $w_p$. Thus `outWork u t T p` is
$d_p(t)$ and `totalAbs u T t` sums its absolute values. In (146),
`rowOverlap` includes both minima. The earlier `overlap_eq` names
the loss minimum alone. At $t=T$ the final interval is empty.
Use `totalAbs_limit` for the limit from the left and
`attained_totalAbs_limit` when the other endpoint moves.

[Compare the two scores](../APulso/CutScoreCompare.lean) before
choosing the last date. In `CutFlow.extra_peak_bound` the same constant
works on both sides of the distinction between $b<T$ and $b=T$.
The comparison with $(V+D)/2$ in `CutFlow.extra_peak_rate` keeps
the start fixed, even when $D=0$.

The short route to (156) is [the difference of roots](../APulso/CutHalf.lean),
[the finite list](../APulso/CutWitness.lean) and
[the right derivative](../APulso/CutRight.lean).
In `CutFlow.missed_joint_scale` fix the tolerance before the
starting date and the deletion allowance. Keep the middle
date and finite list through every allowed deletion and every
later reading. Different entries in that list can supply the
lower bound at different dates. `CutFlow.matched_criterion`
needs only the earlier work and the rates at the split.
It gives an equivalence for joining the prescribed motion.
Whether the limit must vanish remains open.

For a test with one fixed number use
[`CutFlow.matched_threshold_criterion`](../APulso/CutThreshold.lean).
After choosing the starting date, the scaled sum must eventually
stay strictly below $1/262144000$. The same module gives the
extended-real upper limit test. The [annulus example](../docs/annulus.md)
checks why the scalar balances and even the convolution size bound
leave room for larger readings. Its inputs cannot be the projected
nonlinearity of its field.

[Three dates for the same rows](../docs/three-dates.md) gives
two further calculations by hand. With a positive gap the
four tests exceed their limiting total on most late dates.
With the additional upper bound from §1.41.18 along a subsequence,
many of the same rows receive and give on two common intervals.
These conditional calculations are outside the Lean proof.

§2 follows a return stroke, a stopped hoop and the water at one
bead. In [Freeboard](https://protonk.github.io/a-pulso/freeboard/),
watch the two ends of a white stroke. Where has its middle gone?
[Waterworks](../waterworks/) can track hundreds of points on one line.
Run `deno run waterworks/compare.js hoop` from the project root.
[Count crossings](../waterworks/DEFORMATION.md#can-the-hoop-fold-a-line)
with the hoop attached and detached. Joining sampled positions can
miss a fold. The [dye](../waterworks/DEFORMATION.md#what-fits-in-one-cell)
instead counts mass in half-cells, which can mix numerically.
The [film test](../waterworks/impulse_test.js) changes a push and compares
the escaped water under specified later contacts.

For the original console demonstrations and numerical scripts below,
use the [lab checkout](#older-calculations). Its
[toys guide](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/toys.md) shows how to
change the timing and save the current. In §2.2, `red.contact` measures
the blend of the two layers at the red bead. In §2.3, compare it with
`toys.coast(red, 0).a`. [`Water.slow_from_contact`](../examples/Water.lean)
gives their exact relation for the [fitted column](../examples/Water/README.md).
In [`Water.Station`](../examples/Water/Station.lean), `saved` starts
at the contact reading, `surface` takes local column time and `coast`
takes seconds. The station uses $(m,s)$ in m/s. Multiply both by
depth before giving them to `Water.local_coast`.

In [`Water.Fifth`](../examples/Water/Fifth.lean) compare `turns` and
`forward` at the end of §2.3. Use `pair_profiles` to see the
cosines. Theorems `pair_initial` and `pair_layers` check the common
layer averages and integrated square. At any nonnegative local
time `pair_readings` gives attainment and both surface velocities,
and `pair_signs` locates the sole reversal. The [workshop](onboarding/pool.md#23)
asks what the mean can already tell us before that date.
The spill and the motion of the hoop are measurements in Freeboard.
In §2.4 [repeat the stroke with and without a scuff](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/scuff.mjs).
Then isolate two columns. [`Water.Surface.opposed_identifies`](../examples/Water/Surface.lean)
explains what their two sums reveal. In §2.5 the [two taps](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/decision.mjs)
test the [unsigned observations](../examples/Water/Face.lean) at the first
sweep. Which measurements can still change by the end of the tick?
In §2.6 change [the length of the tick](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/arrival.mjs)
and compare two ways to tell when the current reaches a station.
[The one-face test](../examples/Water/Arrival.lean) concerns the two
stored moments in that final sweep. The arrival times are measurements.
In §2.7 [move a probe](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/crossing.mjs) between two rows.
[Water.Crossing](../examples/Water/Crossing.lean) derives the two records
for a common column clock and checks what seven speeds determine.
In §2.8 [follow a white stroke](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/traces.mjs).
[Water.Travel](../examples/Water/Travel.lean) checks the average
and the sampling rule. The gap between a third point and the
midpoint of the tips is a measurement from the numerical replay.

In §§2.9–10 [visit a sealed wave](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/sealed.md)
without intermediate ticks. [Strip](../examples/Water/Strip.lean)
proves the finite evolution, composition, energy identity and estimates
for truncation and residuals. [StripContact](../examples/Water/StripContact.lean)
checks the work of each impulse, the lost positive work on combining
two impulses and the moving tip. [StripDepth](../examples/Water/StripDepth.lean)
and [StripSpeed](../examples/Water/StripSpeed.lean) bound the feedback
of initially still modes. [StripRim](../examples/Water/StripRim.lean)
checks both preparations and locates the first difference in their
elevation derivatives. [The integer sign test](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/certify-strip.mjs)
and [the rational time brackets](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/rim.py) are
separate calculations. The wall stays sealed through both tests.

In §§2.11–14 [open the right wall](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/wall.md).
[Wall](../examples/Water/Wall.lean) follows the arriving wave and solves
for discharge. [WallCutoff](../examples/Water/WallCutoff.lean) checks the
two frequency limits. [WallOpening](../examples/Water/WallOpening.lean)
gives the first-opening test under the stated launch and memory
hypotheses. [Try it again after a closure](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/opening.mjs).
What does a release from the first opening contribute now?
The guide derives the positive response and the rule for transporting
the dated releases. [WallVolume](../examples/Water/WallVolume.lean) uses
the derivative rule to count the volume across all reflected paths.
The [one-mode control](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/telegraph.mjs) and the
[continuous volume enclosure](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/wall-volume.py)
are independent calculations.

In §2.15 take the difference of two discharge histories. The
[work estimate](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/signed-work.md) is a proof by hand
for exact weights at the sample times. [WallWork](../examples/Water/WallWork.lean)
proves the comparison given this estimate and a common monotone outlet law.
In §2.16 [throw water into a corner](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/outlet.md).
The trial uses the immediate drop at the local depth.
[Spill](../examples/Water/Spill.lean) checks how the two layer momenta
change given the total loss through both faces. Compare the effect of
changing the clock with the hand and hoop in motion. The strip argument
does not justify this choice of incident level.

For §§2.17–18, compare the [ordinary pool](../examples/freeboard/)
with the [headless experiments](../waterworks/). The pool draws a line
between two transported tips. Try tracking a third point instead.
When removing a push from the film, specify what later contacts do.
The [replay test](../waterworks/impulse_test.js) checks each continuation
against a run from the start.

The only external mathematical input is [Toromi at
`21497d2c5f175259ac7baea1776362e619e45592`](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/paper/lifetime-observable.rst).
The [dependency](../lakefile.toml) pins the
[formal library](https://github.com/Protonk/toromi/tree/21497d2c5f175259ac7baea1776362e619e45592/formal)
at that revision. Its state, maximal flow, restart and comparison results
enter directly.

## Rebuild the reading copy

From the repository root run

```sh
python3 paper/build.py
```

Use Python 3.9 or later, Pandoc, XeLaTeX and Poppler. The checked build used
Pandoc 3.12.1 and TeX Live 2026 with the standard Pandoc packages,
`float`, Latin Modern and the regular, bold, oblique and bold oblique
DejaVu Sans Mono TrueType faces. Put `pandoc`, `xelatex`,
`pdftotext` and `pdfinfo` on `PATH`.
If XeLaTeX cannot find the faces by filename, set `TTFONTS` to their
directory followed by the path separator, for example
`export TTFONTS="/path/to/fonts:"` on Unix.

The Markdown file is the single manuscript. Use `##` for sections,
`###` for groups and `####` for proof steps. A group in §1 begins
immediately with its first step. Give each step a title, the inputs it
uses and its conclusion. Split a long argument at a mathematical
transition. Keep the headings in `Check.lean` in step with the manuscript.
To keep a step on the page of its immediate predecessor, add its
number to `CONTINUATIONS` in [the builder](build.py). Check the [exercise links](onboarding/) with
`python3 -B paper/onboarding/step.py --check`. Follow the
[index review](../index/) for changed passages.

The builder links references such as §1.9.18, fills in both opening
maps and checks the number of each step against the final printed page.
It sets the print clock, derives the document ID from the source and
layout, and makes two passes in a temporary directory. It rejects
missing glyphs, overfull boxes and unresolved references. Rebuilding
at fixed tool and font versions should leave
`git diff -- paper/A-PULSO.pdf` empty.

## Older calculations

The [lab edition](https://github.com/Protonk/a-pulso/tree/30e34edad0f247e38972788f395aca36faa3fea9)
keeps the [earlier calculations](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/README.md), their inputs
and the original pool workshops together. From the root of a full clone,
open it beside the current tree.

```sh
git worktree add --detach ../a-pulso-lab 30e34edad0f247e38972788f395aca36faa3fea9
cd ../a-pulso-lab
```

Run historical commands in this directory. For the browser trials,
stop any earlier server on port 8000. Run
`python3 -m http.server 8000 --bind 127.0.0.1 --directory site` here and
visit [the toys](http://127.0.0.1:8000/freeboard/?toys),
[the sealed strip](http://127.0.0.1:8000/freeboard/?strip) or
[Impulse](http://127.0.0.1:8000/waterworks/).

Run `python3 -B examples/triads.py` in the lab for the
[two transfer assignments](../docs/transfer-conventions.md) and
the finite example beside §1.28.10. The [script](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/triads.py)
uses only the standard library.
Run `python3 -B examples/edge_derivatives.py` to [compare the whole edge](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/edge_derivatives.py)
with the differentiated equations of motion through order sixteen
in the cosine example. It also checks three directed edges on a
shell with twelve keys.

## Read the formal statements

With the [project toolchain](../lean-toolchain) installed, run these
commands from the root of the current checkout. The lattice estimate in §1.1.4 is imported
explicitly by the client.

```sh
lake build
lake build Toromi.LifetimeLatticeBound
lake env lean -DwarningAsError=true paper/Check.lean
lake env lean -DwarningAsError=true paper/onboarding/Smooth.lean
```

[Check.lean](Check.lean) prints signatures in proof order. Use
go-to-definition on any entry to inspect the proof. For the assumptions
of an individual result, use `#print axioms` in place of `#check`.
Replay the local modules with
`LEAN_NUM_THREADS=2 lake env leanchecker -v APulso RestoreShear Water Freeboard`.
Limiting the workers reduces peak memory during replay.
For a smaller replay, select individual modules. For example,
`lake env leanchecker -v APulso.ThreadHistory APulso.ThreadTurns`
checks those two modules against their imports.
The client checks access to the declarations. Comparing the mathematical
claims with their formal statements still requires reading both.

The guide shortens the names in a few families. In §§1.19.18–45
look up `Products.history` under
`APulso.Interference.Cosine.Profile.Products.history`. For the
three different relay constructions start at `APulso.Relay.wave_law`
in §1.13.3, `APulso.Interference.Relay.launch` in §1.16.1 and
`APulso.Crosswind.Relay.launch` in §1.19.50.

| Proof steps | Where to begin | What to check |
| --- | --- | --- |
| §1.1 The question at a clock | [Unforced laws](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/Lifetime.lean), [speed bound](../APulso/PointSpeed.lean), [small data](../APulso/SmallTail.lean), [single waves](../APulso/Heat.lean) | `observable` is fresh $G$. `minusOne` is $W_{-1}$. Both signed frequencies count. `Scaling.action_rows` gives the change of clock. `Arc.of_coast` connects the unforced flow to the arc estimates. `restart_domain` and `restart_agrees` give the translated times and velocities. |
| §1.2.1–3 A coast and a kick | [Balance](../APulso/Pulse.lean), [advance guarantee](../APulso/ScheduleBudget.lean), [restoring a shear](../examples/RestoreShear.lean) | `History` includes attainment witnesses. `schedule_of_budget` starts with instructions alone. `Example.restore_half` checks the readings before and after the kick at $\log 2$. |
| §1.2.4–6 Applying (1) to obtain (2) and (3) | [Coast comparison](../APulso/TrackCoast.lean), [terminal tests](../APulso/Payoff.lean) | `trajectory_stopped` applies up to contact. `ForcedOn.coast_of_residual` proves arrival. `StableTest.coast_residual` allows failure. |
| §1.3.1–17 A force and a change of history | [Local construction](../APulso/LocalForced.lean), [endpoint bound](../APulso/H3Limit.lean), [continuation](../APulso/Continuation.lean), [replay](../APulso/Intrinsic.lean) | The floor in `forced_of_discount` is required only on attained prefixes. `Arc.response` uses the original suffix. |
| §1.3.18–20 Two tests | [Endpoint](../APulso/ForcedValue.lean), [transported tests](../APulso/Tests.lean), [budget](../APulso/ForceBudget.lean) | `forcedEndpoint` distinguishes absence from an attained state with $G=0$. The same original serves every allowed edit. |
| §1.4 Schedules | [Split cell](../APulso/EditedMesh.lean), [limits](../APulso/MeshLimit.lean), [budget](../APulso/MeshBudget.lean) | Use `Mesh.track_edited` and `Tracks.realized_tendsto` on the eventually attained tail. `Mesh.replay_tendsto` gives the budget case. |
| §1.5 What the future remembers | [Continuation answers](../APulso/Response.lean), [public record](../APulso/Return.lean), [interaction](../APulso/Resonance.lean), [table](../APulso/Terminal.lean), [intervals](../APulso/Certificates.lean) | `History.future_eq_iff` uses unrestricted future queries. `Modes.terminal_table` uses bounded retrospective kicks at cut 3 and controls all subsequent waits. `Modes.terminal_certificates` compares one bit from the edited flow with the words written before the question. |
| §1.6.4 Fixed horizon | [Padding with rest](../APulso/FixedHorizon.lean) | `Modes.no_fresh_memory_at` fixes $H$ before the width. The initial coast is public and moves the cut after the second kick to position 4. The edit date can still vary. |
| §1.6.5 Both clocks | [Interior edit](../APulso/FixedClocks.lean), [horizon edit](../APulso/Physical.lean) | `Modes.no_fresh_memory_between` fixes the physical time $0<\tau<H$ and tests the edited run after the final coast. At $\tau=H$, `History.room.fresh_at_end` gives the answer from $b,d$ alone. |
| §1.6 What finite precision changes | [Obstruction](../APulso/Terminal.lean), [coarse bound](../APulso/Coarse.lean), [physical times](../APulso/Physical.lean), [continuous forces](../APulso/ContinuousMemory.lean) | `physical_reader` chooses the width before the history. `continuous_reader` only needs pointwise convergence for each question. The negative result concerns instantaneous kicks. |
| §1.7.1–4 Vertical scaling | [Rescaling](../APulso/VerticalScale.lean), [replays](../APulso/VerticalReplay.lean) | `vertical_on` takes a global planar coast and a vertical change of initial data and force. `Nine.transverse_all` gives arrival and positivity for every kick amplitude. The estimate in §1.7.8 still uses a small kick. |
| §1.7.5–7 Rows and symmetries | [Accumulated wind](../APulso/RowEnvelope.lean), [band uniqueness](../APulso/StripSilence.lean), [symmetries](../APulso/ThreadStrip.lean) | `RowEnvelope.bound` estimates all rows against the exponential of the accumulated coupling. For uniqueness apply it to the difference after the sources cancel. `Nine.RowSystem.unique` uses a short interval. `Slice.Strip.silent` gives the zero conclusion independently at any amplitude. `Thread.shape` applies this to the full vertical velocity. |
| §1.7.8–15 What a signed observation adds | [Strict comparison](../APulso/PlanarReading.lean), [return](../APulso/SignalReturn.lean), [trace](../APulso/SignalHistory.lean), [orders](../APulso/OneClock.lean) | The fixed profile cancels the direct vertical response. `Nine.simultaneous_return` chooses the profile after the kick to cancel the actual driven rows too. |
| §1.7.16–17 When one profile starts ahead | [Transfer bounds](../APulso/StripBound.lean), [first difference](../APulso/FirstDifference.lean) | `Nine.high_orders_positive` compares late orders. `Nine.first_difference` separates the two profiles at every sufficiently small nonzero kick. |
| §1.8.1–10 What one instant can supply | [First detection](../APulso/StillExample.lean), [row fits](../APulso/RowMatch.lean), [zeros](../APulso/SineZeros.lean), [recovery](../APulso/DateIdentification.lean) | `Slice.Late.identify_finite` uses $m+1$ positive dates. `identify_mixed` trades one for $L$. Each repeated date supplies the next derivative. |
| §1.8.11 Sharpness | [Global shear experiments](../APulso/BandGlobal.lean), [finite data](../APulso/DateIdentification.lean) | `release_global` removes any bound on the vertical input. `identify_at_time` and `miss_one_fewer` show that $m+1$ preselected scalar derivative readings suffice with the stated orders and that $m$ never suffice without $L$. |
| §1.8.12–15 When the dates become one | [Inverse limit](../APulso/DateRelease.lean), [budget](../APulso/ReleaseBox.lean), [scale](../APulso/DateScale.lean) | `Slice.Late.scale_order` gives the exponent for the supremum over scales serving the whole target cube in the specified mode family. |
| §1.9.1–3 The two exposures | [Profile](../APulso/ThreadProfile.lean), [trajectories](../APulso/ThreadLabels.lean), [moving probes](../APulso/ThreadMotion.lean) | `original_follows` gives a common film. `same_overhead` survives the push. `same_velocity` and `different_heights` compare gold with the early cut. [`early_readings`](../APulso/TracerPair.lean) distinguishes the two dates. |
| §1.9.4–7 A negative peak | [Row bound](../APulso/ThreadRows.lean), [curvature](../APulso/Clamped.lean) | `negative_peak_distance` gives $K(x-u)^2\ge 2$ on any chosen prefix. `zero_of_prefix_curvature` uses it to obtain the sign at the finish. |
| §1.9.8 Which coefficient changed? | [Separation](../APulso/ThreadSeparation.lean) | For a kick of four, $19(H-s)^2<8$ and a profile nonnegative on $[s,H]$ and positive somewhere on $[s,H)$, `Nine.four_center` compares edited blue with the original blue wave. `Nine.four_survives` uses $a(H)=0$ to prove a vertical row survives. `Nine.rotate_four_window` compares the fresh readings on return to rest. |
| §1.9.9–11 Seeing the field on the thread | [Symmetry](../APulso/ThreadStrip.lean), [sampling](../APulso/ThreadTrace.lean), [coast](../APulso/TracerPair.lean) | `Thread.profile_opposite` allows arbitrary dates and heights. `Thread.terminal_tests` characterizes exact return to the shear by the rows, the thread or the fresh reading. `Thread.paired_replay` follows them past switch-off. `rise_mirror` and `height_mirror` give the reflection throughout the replay. |
| §1.9.12–17 The two lights | [Error](../APulso/ThreadDynamics.lean), [transfer](../APulso/ThreadBudget.lean), [tail](../APulso/RowBalance.lean), [quartics](../APulso/ThreadPolynomial.lean), [integral](../APulso/ThreadMoment.lean) | `row_balance` sums the inequalities over all rows. `Thread.departure_bound` gives the [weighted estimate](../APulso/ThreadDeparture.lean). |
| §1.9.18 The marked speeds | [Phases](../APulso/ThreadLights.lean), [conclusion](../APulso/ThreadMarkers.lean) | `Thread.markers` evaluates the velocity at the actual transported positions of $0,\pi$. `marked_window` keeps the unit bounds near release. `marked_coast` supplies the replay. No particular length of the interval is claimed. |
| §1.9.19–24 A pulse in every row | [Weights](../APulso/EraseWeight.lean), [derivatives](../APulso/EraseJet.lean), [series](../APulso/EraseSeries.lean), [seed](../APulso/EraseBump.lean), [moments](../APulso/EraseMoment.lean) | `Erase.Seed.recursion` is (8) at $j=m+2$. `Erase.lower` and `Erase.upper` give (9) for the translated seed. Lean index $m$ represents $U_{m+1}$. |
| §1.9.25–26 Closing the velocity | [Central rows](../APulso/EraseRows.lean), [identification](../APulso/EraseSystem.lean), [moving label](../APulso/EraseTrace.lean) | `Thread.rows_of_law` transfers bounded row solutions to the fluid. `Erase.System.follows` tests the velocity at the moving position in all three coordinates. |
| §1.9.27–30 Two pulses | [Estimates](../APulso/EraseSignal.lean), [combination](../APulso/ErasePair.lean), [full paths](../APulso/EraseReturn.lean) | `Erase.opposite` compares the two retained heights after closure. `Erase.two_pulses` fixes the delay before prescribing the gap. `Erase.unit_gap` specializes to a visible separation on the torus. |
| §1.10.1–2 Reflection and placement | [Windows](../APulso/ThreadWindow.lean), [motion](../APulso/ThreadMotion.lean), [pair sums](../APulso/TracerPair.lean) | `Covers.determine` and `invisible_with_endpoints` test reflection and continuity alone. `tracer_pair` preserves the initial sum. `free_heights` in [the history file](../APulso/ThreadHistory.lean) allows independent placement at the push. |
| §1.10.3–5 Recovering the lift | [Prefix](../APulso/ThreadPrefix.lean), [history](../APulso/ThreadHistory.lean) | `Covers.height_gap` gives the cosine ambiguity. `shift_movie` realizes every coefficient. `Covers.one_height_iff` tests the measuring label, and `readHeight_max` gives the sharp error. |
| §1.10.6–7 Losing the turn count | [Positions modulo the period](../APulso/ThreadTurns.lean) | `one_wrapped` defeats a whole trace. `Covers.two_wrapped` suffices with an irrational second cosine. `wrapped_unbounded` keeps the first reading exact while allowing any positive tolerance in the second. |
| §1.10.8–9 A known displacement bound | [Marker placement](../APulso/ThreadRange.lean) | `recover_displacement` recovers the coefficient from one circular reading. `Covers.calibrated_max` gives the exact distance between frames. `sharp_marker` constructs two admissible profiles forcing the lower bound at every marker. |
| §1.11.1–3 The two experiments | [Planar coasts](../APulso/PlanarCoast.lean), [parity](../APulso/TripSplit.lean), [playback](../APulso/TripExperiment.lean) | `Planar.global` covers every planar datum. `Trip.split` sorts the nonlinear interaction. `recorded_parts` and `receiving_equation` specify exactly what is held fixed. |
| §1.11.4–5 The first return | [Rows](../APulso/TripModes.lean), [differentiation](../APulso/TripDerivative.lean), [return](../APulso/TripReturn.lean) | `outgoing_rate` gives both signed coefficients after projection. `returning_rate` isolates the contribution of the odd rows. `early_return` detects it while the original amplitude is below its starting size. |
| §1.11.6–7 Strict comparison | [Spectrum](../APulso/TripSpectrum.lean), [dissipation](../APulso/TripBalance.lean), [phase](../APulso/TripPhase.lean), [comparison](../APulso/TripComparison.lean) | `weighted_strict` requires only one occupied higher row at one time. `kick_real` and `signed` convert a quadratic estimate to a signed comparison. |
| §1.11.8–9 Energy of the change | [Transfer](../APulso/TripTransfer.lean), [shear load](../APulso/TripLoad.lean), [work](../APulso/TripWork.lean), [small shear](../APulso/TripSmall.lean) | `a_transfer` and `b_transfer` retain the full quadratic remainder. `disturbance_bound` integrates `disturbance_rate`, which keeps the dissipation from `damped_work_rate`. For a nonzero kick and a shear of magnitude in $(0,1]$, `weak_shear` gives both strict inequalities at every positive date. |
| §1.11.10–11 A finite gain | [Errors](../APulso/TripError.lean), [comparison](../APulso/TripGain.lean), [conclusion](../APulso/TripBounds.lean) | `gain_rates` supplies both inequalities to `gain`. `amplification` applies to either direction of the kick. |
| §1.12.1–2 One direction and all stopping times | [Translation](../APulso/FrameSpatial.lean), [one row](../APulso/Quadratic.lean), [summation](../APulso/FrameTail.lean), [primitive](../APulso/FrameInput.lean) | `Frame.exists_direction` avoids every resonance. `Frame.input_small` controls every prefix up to the chosen cut. |
| §1.12.3–4 Correct the path and restore the discount | [Residual](../APulso/Impulse.lean), [discount](../APulso/ImpulseDiscount.lean), [endpoint](../APulso/ImpulseValue.lean), [window](../APulso/FrameWindow.lean) | `Arc.impulse_test_value` applies to any small primitive. `Frame.test_window` uses it for a translated force. |
| §1.12.5–6 All clocks, including failure | [Suffix](../APulso/UniformTail.lean), [missing endpoint](../APulso/UniformClock.lean), [one arc](../APulso/GlobalArc.lean), [all clocks](../APulso/FrameGlobal.lean) | `Frame.uniform_test` allows the question to follow the acceleration. `Frame.global_above` gives a single path with positive switch-off readings. |
| §1.12.7–8 Test the velocity or just the discount | [Distance test](../APulso/TestDistance.lean), [tracking](../APulso/FrameTracking.lean), [criterion](../APulso/FrameFloor.lean) | `Frame.tracking` needs only the unforced discount up to the observation. `Frame.positive_iff_floor` needs one common floor across arbitrarily large accelerations. |
| §1.12.9 The original force | [Translation of the vector field](../APulso/FrameCovariance.lean), [mean and fluctuation](../APulso/FrameBalance.lean) | Inspect `Frame.LabMotion` before `Frame.global_lab`. The measured action excludes the mean. |
| §1.13.1–2 Remove a recipient | [Row rates](../APulso/RowGain.lean), [sum of changes](../APulso/Receipt.lean), [two coasts](../APulso/ReceiptCoast.lean), [empty row](../APulso/Recoil.lean) | Compare `Phase.recoil` with `Phase.next_speed` and `Phase.next_power`. The sum in `Brocot.outsideReceipt_sum` ranges over surviving rows, with zeros in the deleted positions. |
| §1.13.3–5 One interval for all links | [Finite chain](../APulso/Relay.lean), [phases](../APulso/RelayReal.lean), [order](../APulso/RelayCone.lean), [infinite chain](../APulso/Immediate.lean) | `Relay.simultaneous` includes net growth. `Relay.immediate` gives positive work on every link at once. `Relay.flux_decay` rules out a common positive lower bound. |
| §1.13.6–8 A rise before a finite stop | [Frozen comparison](../APulso/Freeze.lean), [lattice](../APulso/BrocotLattice.lean), [restart](../APulso/BrocotCoast.lean), [clock](../APulso/BrocotRise.lean) | Read `Brocot.late_responses` in [TailRise](../APulso/TailRise.lean) for the order of choices. `Brocot.late_rise` uses every sufficiently late window. |
| §1.13.9–10 Erase the list | [Three factors](../APulso/BrocotMixed.lean), [ordered signs](../APulso/TailExchange.lean) | `Brocot.mixed_bound` pays for changes of both inputs and the output pairing. `Brocot.exchange` gives two signs at ordered lengths. |
| §1.13.11–12 Observe the list | [Responses](../APulso/Distributed.lean), [common date](../APulso/TailRise.lean), [outside the list](../APulso/ReceiptCoast.lean) | `Brocot.response_budget` fixes one observer and varies the removed pair. `Brocot.distributed` bounds absolute changes on the list. `Brocot.beyond_list` gives a signed lower bound off it. |
| §1.14.1 Move one pair | [Effect](../APulso/PairMotion.lean), [total](../APulso/Incoming.lean) | `Brocot.effect_step` changes a single pair by any real multiple of its increment. `motionEffect_sum` uses the actual velocity derivative. |
| §1.14.2–4 Which neighbour benefits? | [Fields](../APulso/ShearInput.lean), [rows](../APulso/ShearRows.lean), [recovery](../APulso/ShearEffect.lean), [matching](../APulso/ShearMatch.lean), [signs](../APulso/ShearSigns.lean) | `Interference.same_masked_gain` allows every common deletion. `same_input` concerns the intact launches. `Launch.recover` measures the input once more after an erasure. |
| §1.14.5–7 Choose the recipient first | [Many keys](../APulso/LateSpread.lean), [two lists](../APulso/EffectList.lean) | `Brocot.late_spread` escapes any proposed set of at most $N$ keys. Once a key passes the test, `Spread.receives` and `Spread.sends` apply to all lists of that size. |
| §1.14.8–9 Suppress the observer temporarily | [Cost](../APulso/DirectReturn.lean), [consequence](../APulso/ThroughOthers.lean) | Compare `Spread.through_input` and `Spread.through_motion`. Only the input calculation uses the edited state. The two witnesses may differ. |
| §1.15.1–2 A shrinking helper | [Signs](../APulso/RowHistory.lean), [launch](../APulso/DonorExample.lean) | Compare `Interference.Donor.shrinking_supply` and `no_overlap`. The donor's motion helps every row that its presence helps. |
| §1.15.3–4 Bound the rise | [Cube](../APulso/DrawdownLattice.lean), [input](../APulso/DrawdownInput.lean), [bound](../APulso/Drawdown.lean), [integration](../APulso/DrawdownClock.lean) | `Brocot.drawdown_bound` uses only negative work and squared slope. `drawdown_log` follows the rise along a coast. |
| §1.15.5–6 An earlier date | [Omitted work](../APulso/WorkMask.lean), [remainder](../APulso/DrawdownTail.lean), [first visit](../APulso/BrocotRise.lean), [common date](../APulso/LateSupply.lean) | `excess_unbounded` uses a single lower bound for all lists. `late_supply` chooses a time for both tests. |
| §1.15.7–9 Help received | [Sum](../APulso/PresenceSum.lean), [lists](../APulso/PresenceList.lean), [earlier velocity](../APulso/PresenceEnvelope.lean), [helpers](../APulso/RecentSupply.lean), [history](../APulso/LateSupply.lean) | `Supplied.small` bounds the part of the help covered by either exclusion. `Supplied.helper_history` finds earlier growth outside both. |
| §1.16.1–3 Do the groups meet? | [Two launches](../APulso/ShearRelay.lean), [inputs](../APulso/DonorTest.lean), [assignment](../APulso/CompensatedWork.lean), [totals](../APulso/WorkTotals.lean) | `direct_of_totals` finds a growing row helped by a donor. `Interference.Relay.equality` and `no_direct` show why the test is strict. [Combined inputs](../APulso/DonorSplit.lean) checks the invariance of the weighted test. |
| §1.16.4 An empty row | [Derivatives](../APulso/EmptyRecipient.lean), [application](../APulso/ShearRelay.lean) | `direct_after_erasure` compares input lengths at launch. `Interference.Relay.immediately` follows the intact coast. |
| §1.16.5–6 Many donors | [Lists](../APulso/DonorSpread.lean), [band](../APulso/SlopeBand.lean) | `direct_outside` allows a list of recipients. For each passing recipient, `DirectlySupplied.history` allows a fresh list of donors. |
| §1.16.7–8 The cost of avoiding help | [Window](../APulso/BandWindow.lean), [rate](../APulso/BandRate.lean), [alternatives](../APulso/LateDonors.lean) | `band_crossing` places the rise. Use `direct_of_uncovered` for $Y\rho$, `direct_of_integrable_overlap` for $Y\Theta$ and `uncovered_of_avoidance` to test the price of avoiding help. |
| §1.17.1–2 At balance | [Two derivatives](../APulso/RecipientRate.lean), [input lengths](../APulso/BalancedRecipient.lean), [interval](../APulso/RecipientWindow.lean) | Compare `direct_at_balance` with `direct_in_window`. The latter allows both initial readings to be negative. |
| §1.17.3–5 A moving recipient | [Donors](../APulso/ShearCentre.lean), [launch](../APulso/HelpBalance.lean), [reflection](../APulso/CentreTrace.lean), [edits](../APulso/CentreProfile.lean) | `InWind.only_left` tests all donors at the centre. `Profile.outer_pair` in [HelpCost](../APulso/HelpCost.lean) gives the second derivative. `same_centre` gives equality of velocities at every date. |
| §1.17.6–8 A sign at any finite order | [Derivatives](../APulso/HelpOrders.lean), [next pair](../APulso/HelpEdge.lean), [phase](../APulso/HelpChoice.lean), [cost](../APulso/HelpCost.lean) | Use `Profile.fixed_centre` with `vary_norm` for the same initial magnitudes. In `small` the order and weights precede the scale, which precedes the sign. |
| §1.17.9–10 One coast for each list | [Dependence](../APulso/HelpPath.lean), [gap](../APulso/HelpGap.lean), [interval](../APulso/HelpSigns.lean), [preparation](../APulso/HelpPhase.lean), [one earlier date](../APulso/HelpTurn.lean), [all the dates](../APulso/HelpDates.lean) | In `Profile.common_dates` choose the number of dates, then read the quantifiers. `Record` keeps the signs of work and the erasure gap throughout the interval. |
| §1.17.11 Losing help | [Last visit](../APulso/LastLevel.lean), [necessary condition](../APulso/HelpLoss.lean), [crossing](../APulso/HelpDates.lean) | `loss_of_help` works on any attained unforced interval. `Record.between` uses it in the shear. |
| §1.18.1–2 A decision at launch | [Derivatives](../APulso/ContactSeries.lean), [stock](../APulso/DecisionStock.lean), [estimate](../APulso/ContactDecision.lean), [actual coast](../APulso/DecisionCoast.lean) | Use `Recipient.centre` for the two reflected sums. `InWind.decision` bounds a signed combination. `InWind.donors` tests all possible donors. |
| §1.18.3–5 Opposite signs and a common interval | [Five rows](../APulso/DecisionExamples.lean), [row bounds](../APulso/ContactBound.lean), [one interval](../APulso/ContactWindow.lean), [one date](../APulso/DecisionDate.lean) | Compare `choice_twins` with `choice_near`. In `no_return` the interval precedes the coast. In `choose_date` the date also precedes the coast. |
| §1.18.6–7 Beyond the allowance | [Counterexamples](../APulso/DecisionExamples.lean), [compactness](../APulso/StockCompact.lean), [alternative](../APulso/ContactDecision.lean) | The examples `delayed` and `longer_input` agree with the reference history. `reading_alternative` concerns launch coefficients. |
| §1.19.1–3 Continue the rows | [Terms](../APulso/ComplexCoastTerms.lean), [rows](../APulso/ComplexCoast.lean), [joint continuity](../APulso/ComplexCoastJoint.lean), [effect](../APulso/ComplexCoastContact.lean), [actual coast](../APulso/ContactTrace.lean) | `InWind.effect_path` identifies the marked effect at attained dates. |
| §1.19.4–7 Infinite-order silence | [Derivative bounds](../APulso/ContactGrowth.lean), [decay](../APulso/ContactFlat.lean), [silence](../APulso/ContactSilence.lean), [uniform count](../APulso/UniformZeros.lean) | The constant in `Contact.growth` is chosen before the starting order. `ComplexCoast.silence` includes launch. |
| §1.19.8–10 A central reading | [Bound](../APulso/AfterRows.lean), [comparison](../APulso/ContactWitness.lean), [limit](../APulso/ContactLimit.lean), [sign](../APulso/AfterContact.lean), [compact family](../APulso/ContactCount.lean) | `scaled_envelope` applies `RowEnvelope.bound` from §1.7.6 to the rescaled rows with $\sigma(t)=2(1-e^{-t})$. Use `visible_iff` for the class and `late_reading` to recognise its members at a slightly smaller margin. |
| §1.19.11–13 The size of the recipient | [Reference](../APulso/AfterCore.lean), [history](../APulso/DecisionHistory.lean), [rescaled test](../APulso/RescaledDecision.lean), [small stock](../APulso/SmallSigns.lean) | Compare `InWind.from_reference` with `Profile.small_signs`. The wind stays fixed in both. |
| §1.19.14–16 Three launch rows | [Opposite signs](../APulso/VanishingCentre.lean), [five readings](../APulso/ThreeRows.lean) | `moving_zero_limit` concerns the rescaled centre. `ThreeRows.sharp` concerns the first nonzero derivative of the marked effect. |
| §1.19.17 Four readings | [Line and unrestricted launches](../APulso/FourReadings.lean) | Compare `ThreeRows.minimum` with `ThreeRows.larger`. The condition on the two central inputs leaves the marked neighbour free. |
| §§1.19.18–19 One table from one launch | [Coordinates](../APulso/LaunchProducts.lean), [difference test](../APulso/ProductRecovery.lean) | `Products.ambiguous_iff` is exact. `Products.Separates` is sufficient for recovery and a uniform bound on product errors. |
| §1.19.20 Two dates | [Products on the coast](../APulso/ProductHistory.lean) | `Products.history` uses the table twice. `Products.three_history` starts with the five readings alone. |
| §§1.19.21–22 Empty and occupied | [Mix two launches](../APulso/AbsentProduct.lean) | `Products.centre_bound_iff` keeps the same constant for the whole table. For equal readings only, compare `Products.zero_iff_square` and `Products.test_profiles`. |
| §1.19.23 The other three components | [Table test](../APulso/UnitDifference.lean) | `Products.centre_ambiguity_iff` tests the centre. `Products.directions_iff` includes limit directions and tests stability of the entire table. |
| §1.19.24 Four rows | [Reconstruct the difference](../APulso/FourProductRows.lean) | `Products.kept_unique` requires an invertible principal block. `Products.kept_count` counts the retained entries. |
| §1.19.25 The missing square | [Completion](../APulso/ProductCompletion.lean) | `Products.completion_inertia_iff` tests for a symmetric completion with at most two eigenvalues of each sign. `no_extra_rank_iff` gives the case $s=0$. The elimination for $s>0$ is by hand. |
| §1.19.26 A missing limit | [Limit directions](../APulso/ProductLimit.lean) | `Products.approaching_unit`, `limit_unattainable` and `limit_direction` give the example at width two. The characterization of the full closure is by hand. |
| §1.19.27 A chosen reading | [Reading](../APulso/ProductLimit.lean) · [Scaling](../APulso/ProductScale.lean) | `Products.omitLimit_exact` gives uniqueness. On bounded lists `omitLimit_holder` and `omitLimit_sharp` give the optimal exponent for this map. |
| §1.19.28 Counting parameters | [Four rows](../APulso/ProductChart.lean) | `Products.chart_iff` covers the symmetric-front tables of rank at most four. `chart_count` gives $8m-2$ parameters even when the principal block is singular. |
| §1.19.29 A lower bound | [The two outer rows](../APulso/OuterPair.lean) | `Products.delayed_difference` constructs a failure below $5m$. `Products.necessary` applies the bound to any positive launch width. The example of rank at most three for the first $4m$ readings is by hand. |
| §1.19.30 The next difference | [A continuous change of launches](../APulso/NextReading.lean) | `Products.no_crossing` lets the common readings change. Compare the tests in `Products.decides_next_iff` and `Products.stable_next_iff`. |
| §§1.19.31–32 One record | [Centre square](../APulso/CentreReading.lean) · [Three launch tables](../APulso/ThreeTables.lean) · [Two alternatives](../APulso/OneRecord.lean) | `Products.at_most_two` takes three tests on invisible differences. With both alternatives present, `Products.fixed_difference` fixes the signed next difference. |
| §1.19.33 Lines and cycles | [Minor on a line](../APulso/MinorLine.lean) · [Prime cycle](../APulso/CycleLines.lean) · [Equal classes](../APulso/EqualClasses.lean) · [Incidence test](../APulso/RecordLines.lean) | `Incidence.no_shared_line` can use permutations of a larger set. Apply `Products.no_three_of_embedding` to the real directions. |
| §1.19.34 The orbit | [Cycle lengths](../APulso/OrbitSizes.lean) · [Counting with eigenvectors](../APulso/OneOrbit.lean) | `Incidence.orbit_mask` checks the integer calculation on the four lists. `Incidence.orbit_spans` requires the orbit sizes to pass those tests. |
| §1.19.35 Extra measurements | [Exact failure and a stability test](../APulso/ExtraReading.lean) | `Products.bad_extra_iff` needs an actual pair. `Products.stable_of_slice` tests the full real slice. |
| §1.19.36 Ratios | [One coordinate](../APulso/OneCoordinate.lean) · [Orbit tests](../APulso/OrbitTests.lean) | `Incidence.ratio_injective` uses the permitted sizes of a class containing the cycle. `Products.same_direction_of_ratio` compares two pairs of launches. |
| §1.19.37 A pair on a fixed record | [Pair placement](../APulso/PairPlacement.lean) · [Complex test](../APulso/ComplexFour.lean) | Apply `Products.pair_placement` with `h.real` and `h.unique` from the complex four-minor test `h`. |
| §1.19.38 Recognize a launch | [Table test](../APulso/LineRecord.lean) | `Products.launchTable_iff` includes the implications of a zero for the remaining columns. |
| §1.19.39 Straight segments | [Rank](../APulso/LineRank.lean) · [Build a family](../APulso/LineFamily.lean) · [Keep a record](../APulso/LineRecord.lean) | `Products.straight_iff` permits any record. `Products.segment_on_record` keeps the given one. |
| §1.19.40 A common launch | [Formula](../APulso/SharedCorner.lean) · [Test](../APulso/CornerTest.lean) | `Products.common_iff` tests the three candidates. `Products.no_reverse` rules out reversing all three comparisons. |
| §1.19.41 Change the three tables | [Plane](../APulso/TriangleShift.lean) | `Products.Triangle.exists_rival_iff` gives the strict side test. `Products.Triangle.Rival.lift` retains arbitrary imaginary lists. |
| §1.19.42 Compare at every date | [Exchange](../APulso/TriangleShift.lean) · [Two dates](../APulso/ProductHistory.lean) | `Products.Triangle.exchange_gram` adds a common table. `Products.history_difference` and `Products.contact_difference` propagate equality of differences. |
| §1.19.43 One velocity increment | [Kick](../APulso/CommonKick.lean) · [Fields](../APulso/KickWitness.lean) | `Products.commonKick_iff` and `Products.cross_iff_residual` test the table differences. `Products.KickFamily.same_increment` recovers equality of field increments. [`Products.compareOn_iff`](../APulso/KickWindow.lean) tests on an initial interval under `Separates`. |
| §1.19.44 All later comparisons | [Family](../APulso/KickFamily.lean) · [Coasts](../APulso/KickWitness.lean) | `Products.KickFamily.coast_witness` starts with failure of `DecidesCentre` and supplies two families of actual coasts. |
| §1.19.45 One record for everyone | [Three parameters](../APulso/KickRank.lean) · [All fronts](../APulso/SharedKick.lean) | `Products.shared_kick` gives a nonzero table killed by the readings with all three-row minors zero. |
| §1.19.46 A second horizontal wave | [Global coasts](../APulso/CrosswindGlobal.lean) · [Addition](../APulso/CrosswindSum.lean) · [Ordered work](../APulso/CrosswindWork.lean) | `Crosswind.comparison` identifies the measured difference in ordered contributions. |
| §1.19.47 Initial rates | [Launch](../APulso/CrosswindLaunch.lean) · [Derivatives](../APulso/CrosswindRate.lean) | `Crosswind.opening` and `Crosswind.separates` give the initial rate and interval of separation. `Crosswind.generated` follows the new horizontal row. |
| §1.19.48 All later dates | [Reflection](../APulso/FourierFlip.lean) · [Two axes](../APulso/CrosswindAxes.lean) · [Comparison](../APulso/CrosswindComparison.lean) | `Crosswind.split_effect` cancels the mixed terms. `Crosswind.private_iff` gives the exact phase test for this family. |
| §1.19.49 Privacy at a date | [Planar families](../APulso/PlanarFamily.lean) | `Crosswind.Family.work_iff` reduces privacy to the sum of two products in the live motion. |
| §1.19.50 Leave a wave out | [Launch](../APulso/RelayLaunch.lean) · [Rates](../APulso/RelayRates.lean) · [Family](../APulso/RelayFamily.lean) | In `Crosswind.Relay`, `same_kick` identifies the velocity increment. `vacant` and `born` give the horizontal row's value and initial rate. |
| §1.19.51 Account for the recipient | [Finite sums](../APulso/LaunchAcceleration.lean) · [Product](../APulso/MarkedRate.lean) · [Calculation](../APulso/RelayAcceleration.lean) | `Trip.acceleration_right` uses finite support at launch. `Crosswind.Relay.isolate` identifies the surviving input in the second derivative. |
| §1.19.52 Read the sign | [Right derivative](../APulso/OpeningSign.lean) · [Comparison](../APulso/RelayComparison.lean) · [Signal](../APulso/RelaySignal.lean) | In `Crosswind.Relay`, `visible_sign` holds on a short interval. `same_privacy` compares two all-time conditions. `active_hidden` supplies the common nonzero change. |
| §1.19.53 Two axis readings | [Scaling](../APulso/RelayAxes.lean) · [Translation](../APulso/RelayTranslation.lean) · [Phase](../APulso/RelayPhase.lean) | `Crosswind.Relay.private_at` gives the test at each date. At equality, `kick_at_meeting` tests any shared increment. Compare `phase_law` with `signal_law` to see what depends on the date. |
| §1.19.54 Two independent rates | [Launch](../APulso/RelayBalance.lean) · [Inputs](../APulso/RelayBalanceRates.lean) · [Rates](../APulso/RelayBalanceLaw.lean) | In `Crosswind.Balance`, `common` fixes the horizontal motion. `carried` isolates the vertical input and `prescribe` gives both initial rates. |
| §1.20.1–5 Work and deletion | [Middle row](../APulso/MiddleSign.lean) · [Deletion](../APulso/ProductionRemoval.lean) · [Sum](../APulso/Redistribution.lean) · [Separated readings](../APulso/SeparateRows.lean) | Each deletion starts with the whole state. Counting signed keys gives six times production. |
| §1.20.6–10 Earlier growth | [Selecting dates](../APulso/WorkIntervals.lean) · [Growth](../APulso/RedistributionHistory.lean) · [Small work](../APulso/QuietWork.lean) · [Shear](../APulso/WindWork.lean) | Compare the two clauses of `QuietAfterGrowth` with `wind_history` and `wind_signs`. |
| §1.20.11–15 A disc at any interior date | [Real bounds](../APulso/TimeCoast.lean) · [Ray](../APulso/TimeContinuationHeat.lean) · [Majorant](../APulso/TimeMajorant.lean) · [Iteration](../APulso/TimeContinuation.lean) · [Restart](../APulso/TimeEquation.lean) | The real trajectory is compared directly to the iterates on a diameter. The next disc may be smaller. |
| §1.20.16–17 Which zeros persist? | [Analyticity](../APulso/TimeInterior.lean) · [Exceptions](../APulso/WorkZeros.lean) · [Joint bound](../APulso/VisibleWork.lean) | `work_analytic` only requires attainment up to each interior date. `late_visible_work` assumes a finite stop. |
| §1.20.18–20 Earlier work on the same row | [Final interval](../APulso/WorkTail.lean) · [Two bounds](../APulso/WindowBudget.lean) · [Selection](../APulso/RecentWork.lean) | In `late_recent_work` the tolerance precedes the list and the window. The row may depend on both. |
| §1.21.1–3 From release to first contact | [Weights](../APulso/ReleaseCost.lean) · [Difference](../APulso/ReleaseGap.lean) · [Scalar inequality](../APulso/ReleaseBarrier.lean) · [Continuation](../APulso/ReleaseContinuation.lean) | The action in `stopped` belongs to the coast. In `crossing` the forced motion reaches the contact strictly before the horizon. |
| §1.21.4–5 One early release | [At arrival](../APulso/ReleaseTest.lean) · [At a miss](../APulso/EarlyRelease.lean) | `quartic` allows a missing coast. `action_by_horizon` needs a coast through the date. The test in `reached_iff` is strict. |
| §1.21.6 Several switches | [Common interval](../APulso/SwitchCost.lean) | In `unbounded_rise` fix the first switch before choosing a budget. The late cutoff then works for every subdivision. |
| §1.21.7–8 Read before the horizon | [Two cuts](../APulso/ReleaseProfile.lean) · [Shapes](../APulso/ProfileShape.lean) | `product_error` only needs the forced arc to the second switch. `profile_shape` assumes full limits at positive fractions. `reached_profile` even permits varying the fraction. |
| §1.22.1–2 Common rows | [Shear](../APulso/AgreementKernel.lean) · [Future](../APulso/AgreementFuture.lean) · [Inversion](../APulso/Agreement.lean) · [Row comparisons](../APulso/AgreementComparison.lean) | `odd_rates_iff` uses actual arcs on any nonnegative longitudinal frequency. `odd_future_iff` starts a positive interval at the comparison point. `Rows.compare` uses the real rotated line, with summation fixed by decay. |
| §1.22.3–5 A first rate and two divisions | [Sharp bound](../APulso/AgreementPrice.lean) · [Logarithm](../APulso/AgreementLog.lean) · [Neighboring equations](../APulso/AgreementJet.lean) | `price_iff` requires the next even value to vanish. `Window.products` works at zero shear. `Window.values` needs nonzero shear. In `Window.tie` keep the outer odd values. |
| §1.22.6 An interior point | [Finite projection](../APulso/AgreementInterior.lean) · [Supply](../APulso/AgreementBasis.lean) | `basisRows` and `prescribe_low` supply the row solutions. `Rows.realize` puts them on an unforced arc from polynomial data. `coast_plateau` uses initial shear coefficient $1/4$ and leaves the higher rows at the prescribed date unspecified. |
| §1.22.7 Two rates | [Subtraction](../APulso/AgreementComparison.lean) · [Bounds](../APulso/AgreementPrice.lean) | Apply `Rows.prices` after `Rows.sub`. The second bound works without an end condition. Only the difference needs two derivatives. |
| §1.22.8 Every later date | [Positivity](../APulso/AgreementCone.lean) · [Coasts](../APulso/AgreementCoast.lean) | `all_odd` compares two unforced arcs. The interval of strict positivity excludes the starting point and includes the far endpoint. |
| §1.22.9 A common sign | [Sign](../APulso/AgreementSign.lean) · [Forced arcs](../APulso/AgreementForced.lean) · [Full support](../APulso/AgreementSupport.lean) | `forced_pair` realizes both motions with one input. `same_magnitudes` checks every initial key. `six_and_infinite` takes the difference of each motion from its own translate. |
| §1.23.1–2 Each order fixes a row | [Polynomials](../APulso/Cancellation.lean) · [Fractions](../APulso/CancellationFraction.lean) · [Right derivatives](../APulso/CancellationRate.lean) · [Cancellations](../APulso/CancellationOrder.lean) · [Signs](../APulso/CancellationSign.lean) | After `Rows.sub`, reverse the odd signs. In `ratio j` the denominator is the polynomial at row $j+2$. Count order zero in `Rows.delay_iff` and use `Rows.delay_rate` for the next order. |
| §1.23.3–5 The cost at row one | [Leading term](../APulso/CancellationCost.lean) · [Upper bound](../APulso/CancellationBound.lean) · [Bounded line](../APulso/CancellationFinite.lean) · [Cap](../APulso/CancellationBudget.lean) · [Subtraction](../APulso/CancellationCondition.lean) | `OddPair.growth` at base zero supplies both bounds. `Rows.flat_iff` needs only a bound at the point. `coast_rate_iff` caps a finite prefix. `coast_cancel_iff` gives the sharp relative allowance for one more cancellation while keeping the earlier orders zero. |
| §1.23.6 Any positive row | [Predictions](../APulso/CancellationRows.lean) · [Realization](../APulso/CancellationCoast.lean) · [Inside a motion](../APulso/CancellationInside.lean) | `Rows.predict_iff` and `Rows.predict_rate` use target $n+1$ in Lean. `coast_departure` fixes the lower rows at the point and uses initial shear $1/4$. The cutoff applies at the start. |
| §1.23.7–11 Consecutive predictions | [Constant term](../APulso/CancellationDiagonal.lean) · [Taylor coefficients](../APulso/CancellationTaylor.lean) | `Diagonal.det_lower` and `taylor_floor_of_radius` check two inputs. The polynomial recurrence, uniform estimates, differentiated determinants and resulting lower bound for arbitrary positive rows are hand proofs. |
| §1.23.12–13 Reversals | [Gap](../APulso/AgreementInterior.lean) · [Superposition](../APulso/CancellationMix.lean) · [Alternating values](../APulso/CancellationTurns.lean) | `Rows.backward_unique` allows any bounded common shear. `coast_turns` prescribes the order, sign and $m+1$ alternating samples for the decaying shear. The compact zero count and the exact number of simple reversals by Rolle are hand arguments. |
| §1.24.1–2 Prices on intervals | [Two square identities](../APulso/ReturnSquares.lean) · [Excursions](../APulso/ReturnExcursion.lean) | `successive_squares` retains both endpoint terms. `excursion_sum` permits shared endpoints and skipped zeros. The transfer-zero argument and cubic bound are hand proofs. |
| §1.24.3–4 Uniformity of the count | [Backward uniqueness](../APulso/AgreementInterior.lean) · [Superposition](../APulso/CancellationMix.lean) | Compactness at a fixed row, the moving-row construction and the uniform action estimate are proved in the text. |
| §1.24.5–6 Two rates | [Ordered products](../APulso/FourierProducts.lean) | `two_rates_square` stays valid at equality. Only `separate` requires a gap. The correction uses the full forced arc. |
| §1.24.6–7 A persistent cancellation | [Odd data](../APulso/EqualDecay.lean) | `cancellation` uses the two nonzero terms at the central output on an actual attained arc. The added sine is a separate hand calculation. |
| §1.25.1–2 The earlier products | [Forced slope](../APulso/ForcedSlope.lean) · [One delay](../APulso/HeatCredit.lean) · [All ordered pairs](../APulso/PairCarry.lean) | The initial allowance uses the inverse-frequency mass. Each delay stays fixed for one pair. |
| §1.25.3–5 Omit whole rates | [Sparse partners](../APulso/SparsePartners.lean) · [Arrival](../APulso/HeatExcess.lean) | The lists may depend on the finite set and on the whole attained prefix. A single bound must work for all sets and prefixes. The constant test one keeps a subsequent global coast separate. |
| §1.25.6–9 Choose rates by output | [Pair equation](../APulso/PairDuhamel.lean) · [Weights on circles](../APulso/CircleWeights.lean) | Lean checks the product equation, the shared height and the weighted sum given the counts. The block construction and the geometric counts are in the text. |
| §1.25.10–11 Sum over scales | [Shell overlap](../APulso/ShellOverlap.lean) | Lean checks the finite sum with decaying weights. The cube and plane bounds and time integration in (11) are hand proofs. |
| §1.25.12 Both orders | [Recover the sum](../APulso/ReverseOrders.lean) | For unequal lengths the projected sum determines the unprojected sum. This leaves open cancellation across pairs. |
| §1.25.13–14 What a miss requires | [One finite set](../APulso/MovingExcess.lean) · [Force error](../APulso/PairDuhamel.lean) | Lean proves the implication given the bound (11) and checks the error for one pair. The text sums the error over all pairs. |
| §1.25.15–16 Small transporting factors | [Integer determinant](../APulso/ThinPlane.lean) · [Size after projection](../APulso/ReverseOrders.lean) | Lean proves the determinant is zero and the quantitative estimate (16). The shell argument, annulus count and example testing the sixth power are in the text. |
| §1.25.17–20 Test the projected sums | [Finite comparison](../APulso/ProjectedPrice.lean) | Lean checks (17) and the comparison on the smaller set of pairs. The summation in the fifth Sobolev norm, the full equivalence and the cancellation at one rate are hand proofs. |
| §1.26.1–3 Shortest pairs | [Diameters](../APulso/Diameters.lean) · [Crossing pairs](../APulso/QuietCross.lean) | Lean checks the ratio obstruction, the strict decrease of the squared separation and the exact result for a shortest active pair of unequal lengths. |
| §1.26.4–8 The opposite key | [Two routes](../APulso/QuietCircle.lean) · [Descent](../APulso/Diameters.lean) | Lean checks the coordinate identities, the reflection argument in the plane and the rational obstruction. The construction of the frames, the examples and the proof combining the cases are in the text. |
| §1.27.1–3 The whole coefficient | [Rate groups](../APulso/RateClasses.lean) · [Overlapping integrals](../APulso/HeatOverlap.lean) · [Time norm](../APulso/TimeSize.lean) · [Arrival](../APulso/OutputMass.lean) | Lean checks the regrouping, heat estimate and arrival criterion for the full nonlinear coefficient. |
| §1.27.4–7 Simultaneous contributions | [Excess](../APulso/OutputMass.lean) · [Positive components](../APulso/RateClasses.lean) | Lean checks the bound with an arbitrary continuous subtraction and the rates required at one output. The spatial estimate (21), output count and extension to moving choices are in the text. |
| §1.28.1–5 A circular field | [Two inputs](../APulso/SwirlPair.lean) · [Uniqueness](../APulso/HeatMoments.lean) · [Arrival](../APulso/SmoothArrival.lean) | Lean checks the rate at the specified rows, nonvanishing of the heat sum and the equivalence between arrival and a smooth periodic pair for smooth inputs. The circular field, its moments, the common order argument in (24), the shear example and the smooth past are in the text. |
| §1.28.6–8 A bound on the common order | [Square roots](../APulso/RateSpacing.lean) · [Weighted sum](../APulso/RateAverage.lean) | Lean checks the frequency gaps, averaging weights, isolation error and obstruction to a geometric bound at all orders. The strip estimate, integral formula and explicit order bound are by hand. |
| §1.28.9 One restart | [Heat](../APulso/SpatialHeat.lean) · [Iteration](../APulso/SpatialIteration.lean) · [Actual motion](../APulso/SpatialCoast.lean) | `weighted_envelope` passes the bound through the unweighted Picard limit. `no_coast_past` takes failure of every exponential weight as input. That failure for the circular state is proved by hand. |
| §1.28.10 An empty key | [Full input](../APulso/ZeroInput.lean) · [Actual derivatives](../APulso/ZeroInputCoast.lean) · [Geometry](../APulso/EmptyEdge.lean) · [Application](../APulso/EmptyRow.lean) | `Brocot.two_inputs_deriv` needs isolation only at the chosen date. `EmptyEdge.second_derivative` takes the supporting functional, support bounds and one active product as inputs. The external classification in §4.3, the dimension count and the uniform order bound are outside Lean. |
| §1.28.11–14 A past for the launch | [Transport](../APulso/EdgeIteration.lean) · [Cauchy estimates](../APulso/EdgeDisc.lean) · [Contradiction](../APulso/EdgeObstruction.lean) | `EdgeDisc.Control.no_edge` excludes the sequence of derivative norms from the given disc. The planar reduction, identifying those derivatives and applying the common disc to the normal component are by hand. |
| §1.29.1–3 Reflected inputs | [Addresses and periods](../APulso/MirrorAddress.lean) | Lean checks both choices at fixed lengths, the period arithmetic, the index of the cover and the five-sheet example. |
| §1.29.4–7 Missing reflections | [Signs](../APulso/SignMoments.lean) | Lean checks the two signs in every tail under the moment hypotheses. The dilation and simultaneous conclusions for the motion are in the text. |
| §1.29.8–10 Rates and signs | [Traces](../APulso/MirrorTrace.lean) · [Mixed moments](../APulso/SignMoments.lean) | Lean checks the trace recurrence, its denominator, the count by exits and polynomial reweighting. The smooth exceptional profile is constructed by hand. |
| §1.29.11–12 Averaging | [Five sheets](../APulso/MirrorAddress.lean) · [Retained rows](../APulso/SheetReturn.lean) | Lean checks the rate-three enumeration and the exact equation on retained rows. |
| §1.29.13 Which rows to keep | [Converse](../APulso/SheetConverse.lean) | `SheetConverse.classification` gives the subgroup and single-line cases for symmetric selections containing zero. `residual_iff`, `at_rate_iff` and `coast_iff` test the sum, all rates and the initial right derivative of every coast. |
| §1.29.14–17 Actual coasts | [Six contributions](../APulso/CoverCubic.lean) | Lean checks the finite classification at low rates, their coefficients and positivity under the sample bounds. The expansions, estimates, smooth pasts and conclusion on the actual coasts are hand proofs. |
| §1.30.1–2 Cyclic averages | [Translations](../APulso/CyclicSheets.lean) · [Parallel rows](../APulso/ParallelRows.lean) · [Comparison](../APulso/CyclicCoast.lean) · [Projected coasts](../APulso/ProjectedCoast.lean) | Lean proves separation of actual coasts starting with a nonzero rate group. The general descent in §1.26.8, the converse and the translation using a Bézout vector are by hand. |
| §1.30.3–4 Counting labels | [One line](../APulso/ReturnLine.lean) · [Several lines](../APulso/ReturnQuota.lean) · [Joint estimate](../APulso/ReturnMass.lean) | Lean checks (31) on finite sets and the joint bound on the full ordered charges, counting the two signs separately. |
| §1.30.5–9 Discounting the cost | [Output mass](../APulso/OutputMass.lean) · [Integral comparison](../APulso/OutputGauge.lean) | Lean checks the scalar comparison given (33) and the integral estimate after deletion. The derivation of (33), the cutoff and the simultaneous conclusions for the forced motion are hand proofs. |
| §1.31.1–2 Fixed inputs | [Complex extension](../APulso/TimeContinuation.lean) · [Partial sums](../APulso/MaskedCoast.lean) | Lean checks continuity from release, analyticity at positive dates and the subgroup formula. The comparison at all restarts is by hand. |
| §1.31.3–4 Whole intervals | [Zero sets](../APulso/CancellationRecord.lean) · [Actual coasts](../APulso/MaskRecord.lean) | Lean checks (38) and the passage from a lower bound at release to each open interval of a coast. The application to a missed horizon uses §1.30.9 by hand. |
| §1.31.5–8 Shared inputs | [Shear](../APulso/SharedShear.lean) · [Independence](../APulso/ShearJets.lean) | Lean checks alignment, deletions, (39) and independence given the polynomial derivative formulas. Lean also checks the first nonzero order at release. The polynomial recurrence, sign experiment and identification of the delayed transfer with the discrepancy are by hand. |
| §1.32.1–6 Branches and relays | [Allowances](../APulso/SupplyBound.lean) · [Labels](../APulso/SupplyLabels.lean) · [Selection](../APulso/SupplyTree.lean) | Lean checks the cost at rejected rows, positive combined inputs outside any allowed list and a finite tree selection given the local choices. For open masks [the projected equation](../APulso/RelayOmitted.lean) gives (44). The union over all stages here is by hand. |
| §1.32.7–9 Unselected rows | [Convolution](../APulso/SupplyConvolution.lean) · [Integral inequality](../APulso/SupplyEnergy.lean) | Lean checks (47), including its lattice estimate, and the scalar Grönwall step. The [full field](../APulso/RelayArrival.lean) case of (49) supplies the continuation criterion. The general masked estimate and the uncapped depth induction here are by hand. |
| §1.32.10–13 Simultaneous outputs | [Production](../APulso/SupplyRoots.lean) · [Coasts](../APulso/MaskRecord.lean) | Lean checks (51) on finite sets and the scalar excess bound. The [actual balance](../APulso/RelayBalanceX.lean), [rejected rows](../APulso/RelayRejected.lean), [integrability](../APulso/RelayCost.lean) and [absorption](../APulso/RelayAbsorb.lean) give [adjustable (50)](../APulso/RelayCritical.lean) from (48) for the capped rows. The switch-off application here is by hand. |
| §1.33.1–3 Stop separately | [Ranks](../APulso/RelayRank.lean) · [Dates](../APulso/RelayMarks.lean) · [Common term](../APulso/RelayStop.lean) | Lean defines the recursion using the actual heat receipts and proves integrability, openness, monotonicity and existence of an earlier eligible pair. It proves [(54)](../APulso/RelayOmitted.lean) on each active rank and [(55)](../APulso/RelayClip.lean) with clipped iterates. |
| §1.33.4–7 Cost at the stop | [Dual estimate](../APulso/RelayDual.lean) · [Heat](../APulso/RelayHeat.lean) · [Diagonal](../APulso/RelayRank.lean) | Lean checks (56), the finite heat estimate, scalar absorption and the shift in frequency weight on finite sets. The [array bounds](../APulso/RelayArray.lean), [heat comparison](../APulso/RelayEstimate.lean), [source cost](../APulso/RelaySourceCost.lean) and [row limits](../APulso/RelayDiagonal.lean) give (48) at [every fixed depth](../APulso/RelayDepth.lean). There is a direct [depth one proof](../APulso/RelayFirst.lean). |
| §1.33.8–10 Retain a share | [Outputs](../APulso/RelayRoots.lean) · [Inputs](../APulso/RelayLoss.lean) · [Surplus](../APulso/RelaySurplus.lean) | From adjustable (50), Lean finds a strictly interior date and finite rows in (57). It checks (58) even for infinite lists, the remaining component and a positive combined pair. Integrating the remaining component and summing it over all available roots in §1.33.10 are by hand. |
| §1.33.11–12 Distinct names | [History](../APulso/RelayChoice.lean) · [Forests](../APulso/RelayForest.lean) · [Finite family](../APulso/RelayMenu.lean) | Lean chooses [current triples](../APulso/RelayStarts.lean) and [earlier pairs](../APulso/RelayEarlier.lean) on the actual motion. [Names](../APulso/RelayNames.lean) identify opposite signs. [Persistence](../APulso/RelayPersistence.lean) gives one interval for the [whole family](../APulso/RelayActualForest.lean). The additional conclusion for an unforced coast is by hand. |
| §1.33.13–17 Repeated inputs | [Orders](../APulso/RelayOrders.lean) · [Three places](../APulso/RelayVertices.lean) · [Erasures](../APulso/RelayPeel.lean) · [Positive pairs](../APulso/RelayPositive.lean) · [Open interval](../APulso/RelayOpen.lean) · [Deletion](../APulso/RelayDeletion.lean) | Lean checks (60)–(62) for the actual projected terms. From (57) it chooses the pairs in (59) on a common interval, with the sparse bound and removal of any allowed list. |
| §1.33.18 Changing assignments | [Selections](../APulso/RelaySource.lean) · [Heat kernel](../APulso/RelayKernel.lean) · [Arc](../APulso/RelayMotion.lean) | Lean proves (63) for measurable selections of actual incoming orders. It checks the bound on every finite part, summability over all outputs and the integral with the receiving heat factor. |
| §1.33.19 Earlier receipts | [Inputs](../APulso/RelayInputs.lean) · [Prefixes](../APulso/RelayLate.lean) · [Application](../APulso/RelayActual.lean) | Lean proves (64) for the actual marked inputs, the uniform late choice and the constant allowance from the forced energy balance. The [interval theorem](../APulso/RelayInterval.lean) supplies the current contribution and marked inputs from adjustable (50). At every fixed positive depth [the full implication](../APulso/RelayApplication.lean) starts with a missed horizon. The [joint result](../APulso/RelayTogether.lean) includes the forests. |
| §1.34.1–2 Marked squares | [Packing](../APulso/SquarePacking.lean) · [Application](../APulso/Squares.lean) | `Squares.application` gives (65) on the attained interval. The fraction is of the retained positive sum. |
| §1.34.3–4 Common columns | [Lattice planes](../APulso/SquarePlane.lean) · [Row sums](../APulso/SquareMatrix.lean) · [Overlap](../APulso/SquareOverlap.lean) · [Incident sums](../APulso/SquareCharge.lean) | `SquarePacking.Low.test` gives the bilinear form of (66). `SquareTail.below_cut` supplies (67) at dyadic cuts. |
| §1.34.5–6 Largest partners | [Weights](../APulso/SquareWeights.lean) · [Blocks](../APulso/SquareBlock.lean) · [Sets](../APulso/SquareLargest.lean) · [Partition](../APulso/SquarePartition.lean) · [Shell](../APulso/SquareShell.lean) · [Tail](../APulso/SquareTail.lean) | `SquareShell.bound` uses the two orders separately and allows a larger absolute constant. `SquareChange.paired_block` checks the printed factor four. |
| §1.34.7–10 Changes and rates | [Earlier state](../APulso/SquareChange.lean) · [Rate](../APulso/SquareRate.lean) · [Examples](../APulso/SquareExample.lean) | `SquareChange.changed` fixes the deletion list. `SquareRate.stationary_iff` checks the compensation at one date. `SquareExample.table` verifies the three initial readings and right derivatives on global unforced coasts. `SquareExample.every_rate` checks (69) with the participating coefficients fixed. |
| §1.35.1–2 Supplying the remaining rows | [Operation](../APulso/SquareRemainder.lean) | `log_rate` checks (70) on a forced arc. See [diameter](../APulso/SquareCompletion.lean) and [distance](../APulso/SquareDistance.lean) for (71) and (72). |
| §1.35.3–4 Reach a band at a positive date | [Bounds](../APulso/ShearBand.lean) · [Prescription](../APulso/ShearPrescription.lean) · [Coast](../APulso/ShearPrescriptionCoast.lean) | `prescribe_low` solves the finite problem. `approximate` controls the whole terminal line. |
| §1.35.5–7 The next sign | [Weights](../APulso/ShearPrescriptionSquare.lean) · [Contributions](../APulso/ShearPrescriptionEdges.lean) · [Rates](../APulso/ShearPrescriptionRate.lean) | `every_rate` and `detect_square` concern a single line on actual coasts. The countable family and simultaneous choice of radii are by hand. [SquareLong.tail](../APulso/SquareLong.lean) sums (75). |
| §1.36 Fourth roots and continuation | [Arcs](../APulso/QuarterComparison.lean) · [Segments](../APulso/QuarterSegment.lean) · [Joining](../APulso/QuarterFlow.lean) · [Tests](../APulso/QuarterStability.lean) · [Radius](../APulso/SquareSafety.lean) | `attainment` and `switching` give (76). `SquareSafety.uniform` gives one radius on a global coast. |
| §1.37.1–3 Lengths on a miss | [Application](../APulso/SquareWindow.lean) · [Short](../APulso/SquareShort.lean) · [Long](../APulso/SquareLong.lean) | `SquareParameters.choose` fixes the multiplier before the minimum length and mark threshold. |
| §1.37.4–5 Controlling the divisions | [Errors](../APulso/SquareErrors.lean) · [Repair](../APulso/SquareRepair.lean) · [Interval](../APulso/SquareScreen.lean) | `SquareErrors.bound` gives (78). `SquareScreen.interval` preserves the four tests and both local comparisons. |
| §1.37.6 Rates and action | [Rates](../APulso/SquareSensitivity.lean) · [Price](../APulso/SquarePrice.lean) · [Polynomial](../APulso/SquarePolynomial.lean) | `Applies.polynomial_price` requires attainment by the finite preparation. Whether it arrives is open. |
| §1.37.7–8 Separated reversals | [One cut](../APulso/SquareFlip.lean) · [Many cuts](../APulso/SquareFlipSum.lean) · [Diameter](../APulso/SquareFlipPrice.lean) · [Absolute sum](../APulso/SquareVariation.lean) | `SquareFlip.band` locates the change. `Diameter.variation` bounds all the absolute changes on any one square. |
| §1.38.1–2 Moving one place | [Digits](../APulso/ResidueDigits.lean) · [Carry and parity](../APulso/ResidueCarry.lean) · [Paths](../APulso/ResidueTree.lean) · [Bases](../APulso/ResidueBases.lean) | `ResidueBases.count` allows a different failing base at each key. |
| §1.38.3–4 Shares | [Counts](../APulso/ResidueCount.lean) · [Cutoff](../APulso/ResidueShare.lean) · [Application](../APulso/ResidueNow.lean) | `ResidueShare.share` proves (81). The threshold works for every subfamily. |
| §1.38.5–6 Distinct inputs | [Mass](../APulso/ResidueInput.lean) · [Orders](../APulso/ResidueSource.lean) · [Source](../APulso/ResidueSourceCost.lean) · [Heat](../APulso/ResidueHeat.lean) | (82) counts only the shorter inputs. (83) allows each one to serve many earlier outputs. |
| §1.38.7–8 Actual receipts | [Choices](../APulso/ResidueReceipt.lean) · [Share](../APulso/ResidueBridge.lean) · [Eligibility](../APulso/ResidueEligible.lean) · [Signs](../APulso/ResidueRemainder.lean) | At equal lengths, one qualifying order keeps the whole pair in (85). |
| §1.38.9 One interval | [Parameters](../APulso/RelayInterval.lean) · [Exact start](../APulso/SquareWindow.lean) · [Application](../APulso/ResidueWindow.lean) | The original rate and price bounds hold on the same graph. |
| §1.38.10 More earlier choices | [Quadratic count](../APulso/ResidueQuadratic.lean) · [Signed sum](../APulso/ResidueEarlier.lean) · [Both tests](../APulso/ResidueMotion.lean) | The second conclusion in `on_arc` has the extra integral hypothesis (87). |
| §1.38.11 At one output | [Local bound](../APulso/ResidueLocal.lean) · [Signed pairs](../APulso/ResiduePoint.lean) · [Receipt](../APulso/ResidueDirect.lean) | (88) uses the same input squares as (41). No late start is needed when `M` is large enough. |
| §1.38.12–14 Renewing the choice | [Histories](../APulso/ResidueHistory.lean) · [Alternatives](../APulso/ResidueItinerary.lean) · [Application](../APulso/ResidueReturns.lean) | On every move either input of one pair differs in residue from either input of the alternative. The next move can use another modulus. |
| §1.39.1–2 Limiting rows | [First miss](../APulso/TerminalFirst.lean) · [Trace](../APulso/TerminalRows.lean) | `TerminalFirst.first` puts the attained prefixes on one motion. (91) holds without assigning a state at the cut. |
| §1.39.3 Squared distances | [Hilbert space](../APulso/TerminalProbe.lean) · [Balance](../APulso/TerminalEnergy.lean) · [Trace and energy](../APulso/TerminalMass.lean) | `TerminalRows.Run.two_tests` uses the two traces of a given pair of runs. |
| §1.39.4 Joining | [Continuation](../APulso/TerminalJoin.lean) | `join_at` proves (93). The finite witnesses in `fresh` can vary with the date. |
| §1.39.5 Head and tail | [Affine action](../APulso/TerminalHead.lean) | `append` and `tail` give (95) and the radius for all subsequent choices. |
| §1.39.6 The fixed partner | [Continuation in second order](../APulso/TerminalLaplacian.lean) · [Transfer](../APulso/TerminalPartner.lean) | `TerminalPartner.tendsto_lap_pairing_h2` proves (97) for a fixed $H^2$ test. The force is prescribed through the cut. |
| §1.39.7–8 Two dates at each place | [Directions](../APulso/TerminalDigit.lean) · [Dates](../APulso/TerminalDates.lean) · [Orders](../APulso/TerminalList.lean) | `stable` proves (100) for every completion in the ball. |
| §1.39.9 Interchanging the limits | [Application](../APulso/TerminalComparison.lean) | `criterion` characterizes a join. `Witness.at_candidate` assumes that the trace is a state. |
| §1.39.10 Choosing without the end date | [Selection](../APulso/TerminalSelection.lean) | `extend` allows any finite set of earlier dates. The comparisons still use whole arrays. |
| §1.40.1–2 Supplying an input | [Row equation](../APulso/LineMotion.lean) · [High rows](../APulso/LineHigh.lean) · [Convolution](../APulso/LineSupply.lean) · [Budget](../APulso/LineBudget.lean) | `LineBudget.total` charges the same input across all the bands in (106). |
| §1.40.3–4 Different dates | [Bands](../APulso/LineScale.lean) · [Peaks](../APulso/LinePeak.lean) · [Selections](../APulso/LineSparse.lean) | `LineScale.dyadic_row_bound_h3` bounds a row using the third-order norm of a state. `LinePeak.exists_envelope` gives (107). The cutoff in (109) is independent of the selection. |
| §1.40.5 Changing lines | [Two counts](../APulso/LineCover.lean) · [Large steps](../APulso/LineCount.lean) | `LineCover.obstruction` shows why (110) pays for the full step. |
| §1.40.6–7 Substituting the trace | [Uniform selection](../APulso/LineOutput.lean) · [Half the gap](../APulso/LineDefect.lean) | `LineDefect.orders` controls even the sum of absolute differences in (112). |
| §1.40.8–9 Signed orders | [Comparable inputs](../APulso/LineMatch.lean) · [Two cuts](../APulso/LineSignal.lean) · [Common band](../APulso/LineCrowd.lean) · [Application](../APulso/LineDemand.lean) | `LineDemand.Supply.remains` allows any deletion satisfying (108). |
| §1.40.10–12 Consecutive links | [Both orders](../APulso/LineLink.lean) · [Sine ratios](../APulso/LineSine.lean) · [Paths](../APulso/LinePath.lean) | `LinePath.path` takes the finite list in (115) as input. The sharpness example using separate states is by hand. |
| §1.40.13–14 Threshold | [Marking](../APulso/LineRun.lean) · [Actual motion](../APulso/LineEnds.lean) | `LinePath.runs` gives the signed bound on the marked ends. `consecutive` locates them by band and line. |
| §1.40.15–16 Both signs | [Loss](../APulso/LineLoss.lean) · [Order of limits](../APulso/LineDrop.lean) · [Opposite signs](../APulso/LineSigns.lean) | `LineWork.drop` permits any integrable allowance in (119). |
| §1.40.17–18 Supplying the rows | [Output count](../APulso/LineWork.lean) · [Input lines](../APulso/LineFeeding.lean) · [Simultaneous selections](../APulso/LineBoth.lean) · [Deletion](../APulso/LineKeep.lean) | `LineWork.both` gives (123) on both signs at one date. The bands need not agree. |
| §1.41.1 Add a helper | [Signs](../APulso/CutFlow.lean) · [Cancellation](../APulso/CutTransfer.lean) · [Launches](../APulso/CutRelay.lean) | `CutFlow.cross` gives (125). Even keeping every destination does not determine the new sum. |
| §1.41.2–3 Recover the gap | [Balance](../APulso/CutBalance.lean) · [Limit](../APulso/CutLimit.lean) | `CutFlow.restart` gives (126) for every fixed attained start. `CutFlow.rows` sums the signed singleton integrals. |
| §1.41.4–5 Restrict the destinations | [Lists](../APulso/CutReach.lean) · [Price](../APulso/CutWindow.lean) · [Integrals](../APulso/CutReturn.lean) | `CutFlow.finite` passes to the limit in the error in (129). |
| §1.41.6 New sources and destinations | [Two enlargements](../APulso/CutReturn.lean) · [Iteration](../APulso/CutRepeat.lean) | `CutFlow.step_two` allows different multipliers. `CutFlow.repeated` gives (132). |
| §1.41.7–8 The third key and the middle layer | [Three keys](../APulso/CutThird.lean) · [Disagreement](../APulso/CutMiddle.lean) | `CutFlow.confined` gives (133). `CutFlow.middle_difference` gives (134) with the signs retained. |
| §1.41.9–10 Two signs | [Row estimate](../APulso/CutGain.lean) · [Losses](../APulso/CutLoss.lean) | `CutFlow.loss_bound` gives (135) and `CutFlow.linear` gives (138) on finite lists. |
| §1.41.11 Joining | [Gain criterion](../APulso/CutJoin.lean) · [Logarithm](../APulso/RelayArrival.lean) | `CutFlow.criterion_weight` includes (136). `CutFlow.absolute_of_joins` takes absolute values before integration. |
| §1.41.12 Doubling | [Counting](../APulso/CutCount.lean) · [Signed test](../APulso/CutTest.lean) | `CutFlow.change_criterion` and `CutFlow.change_diverges` give the two alternatives in (140). |
| §1.41.13–14 A repeated unit | [Transfers](../APulso/CutChain.lean) · [Prices](../APulso/CutPrices.lean) | Compare `CutChain.pay` and `CutChain.necessary` on the same lists. |
| §1.41.15 What the layers keep | [Varying the unit](../APulso/CutLeak.lean) | `CutLeak.layer_moment` gives three per layer after the root. `CutLeak.exhaust` gives the limiting outward amount. |
| §1.41.16 Heat and both inputs | [Cuts](../APulso/CutRadius.lean) · [Signed excess](../APulso/CutRadialCost.lean) · [Input tail](../APulso/CutRadialInput.lean) | `CutFlow.input_tail` gives (143) on arbitrary finite lists beyond the cut. |
| §1.41.17–18 A positive gap | [Transfer](../APulso/CutRadialFlow.lean) · [Lower bound](../APulso/CutLower.lean) | `CutFlow.radial_excess` and `CutFlow.half_moment` hold for the original motion. `CutLeak.subcritical` with base two tests the table. |
| §1.42.1–2 Two vacancies | [One suit](../APulso/Ace.lean) · [Run scanner](../site/ace/deck.js) | `Ace.one_hole` uses the whole suit. `Ace.vacancies` removes an ordinary card. `Ace.both` locates the six allowed holes. |
| §1.42.3–4 Two orders of limits | [Late gains](../APulso/CutLate.lean) · [Split](../APulso/CutSplit.lean) · [Both overlaps](../APulso/CutRemainder.lean) · [Absolute sums](../APulso/CutShort.lean) | `CutFlow.totalAbs_split` keeps the exact error. Compare `CutFlow.extra_limit` with `CutFlow.attained_totalAbs_cont_iff`. |
| §1.42.4–7 Separate dates | [Two moves](../APulso/BalancedDates.lean) · [Score](../APulso/CutSelectedScore.lean) · [Squares](../APulso/CutSelectedEnergy.lean) · [Full test](../APulso/CutSelection.lean) | `CutFlow.selectedExtra_summable_iff_energy` gives finiteness. `selectedExtra_limit_iff` and `selected_energy_limit_iff` allow rowwise convergence of dates. The two strips and the full range of separate totals are by hand. |
| §1.42.5–7 The same row | [Overlap](../APulso/CutOverlap.lean) · [Return to the earlier bound](../APulso/CutPeak.lean) · [Sum](../APulso/CutPeakSum.lean) · [Both scores](../APulso/CutScoreCompare.lean) | `CutFlow.peakRow_bound` gives (149). `CutFlow.peak_sandwich` and `CutFlow.peak_end_sandwich` distinguish the two lines of (150). `extra_peak_bound` adds the extra score to both lines. |
| §1.42.8–9 The rate on a miss | [Scores](../APulso/CutScoreRate.lean) · [Held cube](../APulso/CutSlope.lean) · [Fixed start](../APulso/CutScoreCompare.lean) | `CutFlow.extra_peak_rate` compares both scores with $(V+D)/2$ at a fixed start. `CutFlow.extra_moving_start` varies the earlier date. `CutFlow.missed_slope` includes the prescribed force. |
| §1.42.10–11 Use a finite list | [Weight](../APulso/CutWeight.lean) · [Derivative](../APulso/CutWeightRow.lean) · [Sum](../APulso/CutWeightSum.lean) · [Band](../APulso/CutBand.lean) · [Integration](../APulso/CutClock.lean) · [Join](../APulso/CutRate.lean) | `CutFlow.joins_of_totalAbs_bound` uses one tolerance. `joins_of_small` follows. The recurrence in §1.42.11 is by hand. |
| §1.42.12–13 The next date | [One step](../APulso/CutHalf.lean) · [Criteria](../APulso/CutThree.lean) | Compare `CutFlow.short_step`, `CutFlow.midpoint_test` and `CutFlow.drop_test`. |
| §1.42.14–15 Remove rows | [Finite approximation](../APulso/CutPeakTail.lean) · [Band bound](../APulso/CutPeakCount.lean) · [Quantifiers](../APulso/CutWitness.lean) | `CutFlow.missed_witness_bound` keeps the constant in (154) for all later attained dates. |
| §1.42.16–17 Giving together | [Rates](../APulso/CutRight.lean) · [Count](../APulso/CutRightWitness.lean) · [Two dates](../APulso/CutMatched.lean) | `CutFlow.missed_joint_scale` combines (154) and (155). `CutFlow.matched_criterion` gives (156). |
| §1.42.17 A fixed bound | [One threshold](../APulso/CutThreshold.lean) | `CutFlow.missed_matched_bound` finds arbitrarily late dates at or above the threshold. `matched_threshold_criterion` and `matched_limsup_criterion` give both tests. |

The project also studies feedback forces, general eventual signs and
other experiments. They are outside the argument of this draft. In
particular §1.8 uses its own zero count. It does not assume a
general asymptotic expansion of the unforced flow.
