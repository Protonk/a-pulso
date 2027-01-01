# Editorial plan for the a-pulso manuscript

The [reading draft](A-PULSO.pdf) has three independent starting
points. Keep §0 to the organization and the page rule. §1 contains
the Navier–Stokes problem and proof, §2 Freeboard and headless Waterworks,
§3 methodology and practical replication, and §4 the sources. The
abstract reports established results. Keep the aspirational abstract
in [BRASS-RING.md](BRASS-RING.md). The general regularity proof
and discussion of recent announcements remain to be written. This plan and the
[proof guide](README.md) stay outside the article.

## Where to turn the page

The first page of §1 poses the problem and maps the groups below.
Place each group title with its first step. Keep each numbered step
on a single page. If a proof runs long, split it where a new result
becomes available. Keep proof steps out of §§2–4.

Start a new page by default. Share a page only when consecutive steps
depend directly on one another, the argument reads best as a whole
and the text fits at the usual size with at most minor edits. For
example, §§1.9.14–15 derive a bound for one row and sum that very
bound. A change of question can justify a page turn even when both
steps would fit.

Use the same numbers and titles in [the importing client](Check.lean).
When one formal argument covers several steps, identify the relevant
part of the proof for each step. The [builder](build.py) checks
the sequence of headings and the printed pages. Keep the exercises
separable by step when the pages change.

## The question that holds the paper together

At an attained instant of a forced evolution, what would happen if the
force were turned off?

Now change one earlier intervention and let the same force continue.
Did the edited run reach that same clock? If so, what unforced future
is available there? How much of the original flow must we have retained
to answer these questions? This gives the original motion two precise
roles. It supplies a bound on the growth of a disturbance, and its
signed velocity enters the equation that determines the disturbance.

The manuscript should let a reader follow a single experiment from
the definition of the reading to a limit on what can be recovered.
The library can support many more experiments than the paper needs.

## What the reader is allowed to need

The proofs in §1 may depend on one external mathematical source, Toromi at
[`21497d2c5f175259ac7baea1776362e619e45592`](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/paper/lifetime-observable.rst).
Use the full revision and a permanent remote link in the article.
The companion library consumes the
[interface at the same revision](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/Lifetime.lean).
A change of revision requires checking the borrowed statements again.

Credit a construction where it helps the reader use it. In §4
distinguish a source we followed from a comparison we found later.
Give the precise point of contact and any difference in hypotheses.
Keep consequences requiring further external results separate and
identify their extra inputs.

Write down the domain, conventions and precise statements we take
from Toromi. The initial list covers the maximal periodic flow,
attainment, action, positivity of the lifetime observable, restart
and residual comparison with the price of a join. Extend that list
only when an actual proof uses another fact. Reuse the underlying
states, flow and results directly. Check for an existing declaration
before adding any new one.

Everything else needed to follow the mathematics goes in the article.
Define every experiment, observable and hypothesis in mathematical
language. Supply the proof of every new assertion there. Allow internal
references to explicit earlier statements. When a section uses a prior
result, restate the part applied and verify its hypotheses at that
clock. Attach the relevant definitions and prior statements to each
section during individual review.

Keep the mathematical argument of §1 independent of proof identifiers,
code, numerical experiments and working notes. Reconstruct arguments
from the equations. An indispensable external result beyond the permitted
foundation requires a self-contained proof and verification, a narrower
claim or exclusion. Let the reader use the library through Freeboard
and the headless trials in §2. Keep declaration names and source maps in the
guide. Give a practical example of checking a statement in §3. Keep
the wider verification record out of the paper.

## Editorial questions for the first twelve groups

| Group | What the group must establish |
| --- | --- |
| §1.1 The question at a clock | State the projected equation, admissible fields and regularity. Distinguish attainment, fresh $G$, accumulated action $A$ and discounted $Q=e^{-A}G$. Introduce the exact unforced facts used below. |
| §1.2 A coast and a kick | Derive the signed balance law, the discounted price of each change and the strict margin that pays for the entire unforced tail. Include a hand derivation showing why restoring a velocity can leave a different discount. |
| §1.3 A force and a change of history | Define a prescribed continuous force and an edit at a physical time. Derive the disturbance equation. Prove the continuation test using the original suffix action. Give the separate construction from initial data and a force budget. Keep attainment separate from globality after switch-off. |
| §1.4 From schedules to the forced experiment | Integrate the force on each cell. Price the pending impulse when an edit splits a cell. Prove convergence of the endpoint, action and fresh reading under the stated path hypotheses, then give the budget corollary. |
| §1.5 What the future remembers | Derive the exact information in all continuation answers. Ask the retrospective question with the order of observation, erasure and intervention fixed. Exhibit matching original records with different edited fresh $G$ and explain the nonlinear transfer that survives return to rest. |
| §1.6 What finite precision changes | Specify the reader's retained data, allowed interventions and error. Prove the obstruction from concentrated histories and the positive result under common short-interval action control. Keep the exact and approximate questions distinct. |
| §1.7 What a signed observation adds | Derive the transported vertical equation and its observation from the full velocity. Show how the direct heat response can cancel after transferring a signal. State precisely which experiments vary amplitude, which vary observation time and which hold the force fixed. |
| §1.8 What one instant can supply | Set out the limits of partial observations at release. In the finite odd-mode family at a positive coast time prove the zero count with multiplicity, recovery from repeated dates and the sharp scale for coalescing dates. Explain both the role of the limiting amplitude and the restriction on the input family. |
| §1.9 Tracer velocities at release | Give the exact tracer paths, the comparison at a kick of four, the detection of the field on the thread and the speed bounds for labels $0$ and $\pi$. Distinguish the instant of switch-off from the subsequent interval of signed motion. Construct the two pulses giving identical velocities and a prescribed permanent height difference. |
| §1.10 Half a movie and one height | Recover a frame by reflection, characterize the displacement missing from a speed record and choose a marker when the earlier displacement is bounded. |
| §1.11 Playing a flow back to itself | Compare a participating wave with a recording. Identify the transfer out and back and the finite gain. |
| §1.12 The unforced reading from forced runs | Choose one constant acceleration before the state, date and test. Recover the unforced reading from the infimum over all dates. State the mean and projected equations separately and keep the affine pressure explicit. |

In §1.3 prove the price inequality on an arbitrary **already
attained prefix**. Obtain a common positive lower bound on its weight
from the budget. Only then use local existence and continuation to
reach the horizon. For replay, use the corresponding comparison on
the original suffix. This order prevents a circular appeal to a
solution on the very interval whose attainment is at issue.

Keep a list of unselected results outside the article. The feedback
examples change what it means to replay a force. Include them only
as an explicitly separate experiment if needed to delimit a claim.
The general eventual-sign assertion needs analytic inputs still
unproved here. The finite-mode result in §1.8 uses its own
zero count. Recovery of an arbitrary transverse profile by varying
the intervention amplitude and reading only one signed value at the
fixed horizon also remains open. Neither is a premise of this draft.

## How to close a section

1. **Inventory the claims.** Astra records the proposed statement,
   inputs, order of quantifiers, dependencies and public declaration
   for each result, including examples and transitions between sections.
   Mark each dependency as inherited, proved here, open or excluded.
2. **Write the mathematics.** A Sol/Luna pair derives the section from
   its question and stated inputs. The pair checks the corresponding
   library statements with a small importing client. When a needed
   implication is missing, prove it in a reusable module or revise the
   claim before admitting it.
3. **Exchange work.** At the midpoint the next pair takes over the
   argument using the proposed text and declared inputs. It must use
   the result for its own next step and try to break it at an endpoint
   or by changing a quantifier. The original pair works forward from
   the other's result. For a single section, swap author and reader.
   Resolve disagreements in both the statement and its proof.
4. **Read in isolation.** A reader with only the section, its supplied
   mathematical preliminaries and the pinned source must be able to
   recover every object and implication. Check in particular which
   data exist, which clock is used, what survives erasure and what
   is being measured. Send every implicit assumption back for repair.
5. **Integrate.** Astra reconciles notation and constants, removes
   duplicated arguments and checks each transition in order. Rebuild
   the library, audit assumptions, replay the kernel and build the
   editable manuscript and PDF from a clean checkout. Inspect the
   PDF, internal references and external links. Commit complete
   sections in reviewable layers on main.

## Handoffs to revisit on revision

* When a later section uses a coast under comparison, verify the strict
  arrival margin in (2). Equation (3) also works when arrival fails.
* Keep the scheduled impulse anchored at the start of a split cell.
  The approximation applies to each specified edit. In §1.6 the
  recurring word must be chosen before the question.
* In §1.7 distinguish the fixed profile from the profile selected
  after the amplitude is known. Keep both separate from the finite
  family of initial profiles in §1.8.
* In §1.8 count a repeated date only if a new derivative is supplied.
  Count the limiting amplitude separately when supplied. It saves
  one finite observation. The prescription problem still fixes $L=0$.

The [importing client](Check.lean) follows the numbered steps.
Maintain it alongside the proof guide when a statement or its public
name changes.

## The companion artifacts

Keep a single editable [Markdown manuscript](A-PULSO.md) and use
the [Pandoc, XeLaTeX and Poppler builder](build.py). Check for missing
symbols, clipped mathematics and unresolved references. Limit the
article build inputs to the manuscript sources and typography. Inspect
the rendered links as well as the source. Maintain a separate library
guide and statement index so a downstream user can
import the results without reconstructing the proof order.

The [front page](https://protonk.github.io/a-pulso/) puts the same
pool as [Freeboard](https://protonk.github.io/a-pulso/freeboard/) in
the reader's hands. Start §2 with a stroke the reader can try. Pair the
ordinary pool with a headless Waterworks run. Identify the measured
state, the visible marks we supply and the inferences they cannot
support. Distinguish replaying recorded pushes from letting a contact
respond to the changed water. Keep the [lab instructions](README.md#older-calculations)
with the historical measurements. Identify the part of each numerical
calculation covered by the Lean proof.
