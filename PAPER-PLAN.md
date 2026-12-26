# Plan for the first a-pulso manuscript

This is an editorial plan for future contributors. It stays outside the
article. The first edition will be a complete mathematical argument
with two explicitly unfinished sections, **Demonstration** and
**Methodology**. The title page and contents should identify that
status. Each unfinished section gets a heading and a single status
sentence. No conjectural result, promised experiment or pending proof
belongs there.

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

Allow one external mathematical source, Toromi at
[`21497d2c5f175259ac7baea1776362e619e45592`](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/paper/lifetime-observable.rst).
Use the full revision and a permanent remote link in the article.
The companion library consumes the
[interface at the same revision](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/Lifetime.lean).
A change of revision requires checking the borrowed statements again.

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

No other project, paper, working note, program, proof identifier,
machine transcript or arithmetic run enters the article as a reference
or source of evidence. Reconstruct arguments from the equations.
Keep provenance and the claim-to-declaration map in the editorial
material. An indispensable external result beyond the permitted
foundation requires a self-contained proof and verification, a narrower
claim or exclusion. The two future sections inherit these rules.

## Proposed mathematical sequence

| Section | What the section must establish |
| --- | --- |
| 1. The question at a clock | State the projected equation, admissible fields and regularity. Distinguish attainment, fresh $G$, accumulated action $A$ and discounted $Q=e^{-A}G$. Introduce the exact unforced facts used below. |
| 2. A coast and a kick | Derive the signed balance law, the discounted price of each change and the strict margin that pays for the entire unforced tail. Include a hand derivation showing why restoring a velocity can leave a different discount. |
| 3. A force and a change of history | Define a prescribed continuous force and an edit at a physical time. Derive the disturbance equation. Prove the continuation test using the original suffix action. Give the separate construction from initial data and a force budget. Keep attainment separate from globality after switch-off. |
| 4. From schedules to the forced experiment | Integrate the force on each cell. Price the pending impulse when an edit splits a cell. Prove convergence of the endpoint, action and fresh reading under the stated path hypotheses, then give the budget corollary. |
| 5. What the future remembers | Derive the exact information in all continuation answers. Ask the retrospective question with the order of observation, erasure and intervention fixed. Exhibit matching original records with different edited fresh $G$ and explain the nonlinear transfer that survives return to rest. |
| 6. What finite precision changes | Specify the reader's retained data, allowed interventions and error. Prove the obstruction from concentrated histories and the positive result under common short-interval action control. Keep the exact and approximate questions distinct. |
| 7. What a signed observation adds | Derive the transported vertical equation and its observation from the full velocity. Show how the direct heat response can cancel after transferring a signal. State precisely which experiments vary amplitude, which vary observation time and which hold the force fixed. |
| 8. What one instant can supply | Set out the limits of partial observations at release. In the finite odd-mode family at a positive coast time prove the zero count with multiplicity, recovery from repeated dates and the sharp scale for coalescing dates. Explain both the role of the limiting amplitude and the restriction on the input family. |
| 9. Demonstration | Reserved for the future demonstration. |
| 10. Methodology | Reserved for the future account of the method. |

In section 3 prove the price inequality on an arbitrary **already
attained prefix**. Obtain a common positive lower bound on its weight
from the budget. Only then use local existence and continuation to
reach the horizon. For replay, use the corresponding comparison on
the original suffix. This order prevents a circular appeal to a
solution on the very interval whose attainment is at issue.

Keep a list of unselected results outside the article. The feedback
examples change what it means to replay a force. Include them only
as an explicitly separate experiment if needed to delimit a claim.
The general eventual-sign assertion needs analytic inputs still
unproved here. The finite-mode result in section 8 uses its own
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

Begin with sections 1 and 2 and the statement of the retrospective
experiment in section 3. The first handoff should force the next team
to say exactly when it is allowed to restart and whose action pays
for the next step.

## First handoff for the proof library

These are starting points for the editorial index. Keep them out of
the article. The names in the first row are in `Toromi.Lifetime`.
The rest are local to `APulso`.

| Mathematical step | Existing declarations to examine | Question for the receiving pair |
| --- | --- | --- |
| Borrow the unforced laws | `observable_pos_iff_global`, `observable_restart`, `observable_lipschitz`, `observable_residual` | Where does each law require attainment and where may a comparison outlive the true solution? |
| Compose the operations | `kick_bound`, `History.balance`, `History.variation_le_cost`, `History.switchOff` | Does the price use the discount just before each kick? Does the tail bound include all action already spent? |
| Pass to the force | `ForcedOn.increment`, `Arc.reserve_of_budget`, `forced_of_discount`, `forced_of_budget` | Which inequality holds along a supplied prefix and which result constructs a path? |
| Change the past | `Arc.disturbance_iff`, `Arc.replay`, `replays_of_budget`, `forcedValue_pos_iff`, `forcedSwitchOff_pos_iff` | Can we fix the original flow before the choice of intervention, and what exactly does each positive test certify? |
| Compare with the schedules | `Mesh.track_edited`, `Mesh.edited_tendsto` | Is the jump placed at its prescribed time even when the partition misses it? |

The 19 declarations above have passed an import and type check. This
establishes a starting list. The first mathematical acceptance test
is a standalone reading of sections 1 and 2
followed by a derivation of the forced prefix estimate from their
stated ingredients. If a missing assumption appears, return it to
the section where its object was introduced. Keep the small client
used to test each statement with the companion library.

## The companion artifacts

Keep one editable manuscript in `paper/`. Use reStructuredText and a
reproducible PDF build following Toromi's layout. Check for missing
symbols, clipped mathematics and unresolved references. Limit the
article build inputs to the manuscript sources and typography. Inspect
the rendered links as well as the source. Maintain a separate library
guide and statement index so a downstream user can
import the results without reconstructing the proof order. Later, give
the web page one complete experiment whose inputs, intervening motion
and measured consequence correspond to a proved statement. A promising
candidate is a flow that returns to rest and acquires a different fresh
reading after a common intervention. The mathematical conclusion must
already be secure before visualization. Leave the choice and production
of the demonstration, the methodology text and the purpose of the
additional artifact open.
