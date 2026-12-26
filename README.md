# a-pulso

**At any instant in a forced Navier–Stokes evolution, what would happen if we turned the force off?**

Read the current velocity $u$ as initial data for a fresh, unforced flow.
[Toromi's lifetime observable](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/paper/lifetime-observable.pdf)
$G(u)$ is positive exactly when that flow lasts forever. It says nothing
by itself about how long we can keep applying the force.

Our first result tracks the discounted value $Q=e^{-A}G(u)$, where $A$ is
the integral of the squared Wiener norm of the velocity so far.
**Unforced coasts preserve $Q$.** A kick by $d$ changes it by at most
$3e^{-A}W_{-1}(d)$, with each Fourier amplitude weighted by inverse frequency.
If the sum of these prices stays below the initial $G$, we can bound
the action already spent **plus** the action of the entire unforced future.

[Read the short account](docs/switch-off.md) for the definitions, the signed
balance law and the corresponding estimate on an existing forced path.
[Replaying a jump under a continuous force](docs/continuous.md) proves
mesh convergence in Lean given a regular path on each side of the jump.
The [construction of a forced path](docs/cells.md) under a strict budget
and a separate [stability estimate](docs/stability.md) for cumulative
impulses remain on paper.

## What can we learn about the past?

[Causal archaeology of a flow](docs/causal-archaeology.md) asks which
questions survive the loss of the signed intervention history. For
arbitrary Toromi states, the full table of future discounted switch-off
answers identifies exactly the current field and accumulated action.

Now give the observer that table, the net impulse and a scalar record at
every kick. On a family of returning shears, answering even **one yes-or-no
question** about a past intervention selected later from $k$ possibilities
requires exactly $k$ additional bits. The proof compares two actual runs
with the same subsequent interventions. The time and action of the original
runs can both be arbitrarily small.

Run `python3 -B examples/archaeology.py` to see how one record permits
all eight answer patterns on three loops.

## How much must we remember at fixed accuracy?

**If the extra kick is announced first, one finite message suffices,
however many times we intervened.** Fix the horizon, strict budget
margin and positive error tolerance.
Once the signed schedule is gone, choose any mark. From the message
and a time bin alone the reader can estimate the change in $-\log Q$
if we insert the kick there and replay all later interventions.

[How much of a flow must we remember?](docs/fixed-accuracy.md) gives the
bound for general finite histories and a frequency-independent bound
for a single shear. Run `python3 -B examples/fixed_accuracy.py` to test
the shear estimate against every marked replay using rational arithmetic.

**If the reader chooses the kick later, no uniform bit bound survives**
at sufficiently small fixed error. [Three kicks and a fixed mark](docs/late-kick.md)
are enough. A question about cancellation can identify a hidden direction
even when all the edited runs for that question end at the same velocity.
Run `python3 -B examples/late_kick.py` to see the exact answer table.

## Can the past change the unforced future itself?

**Yes.** A [nonlinear interaction](docs/terminal.md) turns a match
between two high frequencies into a slowly decaying wave. It reveals
a hidden direction in the fresh $G$ even after an unforced wait.

Keep the same class of three-kick returns. Give the reader a kick
budget $0<r\le1/24$ in $W_{-1}$. No finite message guarantees error
$r^2/100000$ in $G$ for every kick in that budget.
At error $16r^2$ one constant answer works. The precise threshold
is open. Run `python3 -B examples/terminal.py` to check the bounds
on five directions using rational arithmetic.

## What if the original action cannot concentrate?

**One finite message then suffices for every late kick and every
physical insertion time.** Keep the strict margin and a bounded horizon.
Ask for the fresh $G$ after replay. Given the chosen kick, the reader
uses just the message, the original terminal velocity and the insertion
and end times. The insertion can even fall inside a coast.

[One time scale is enough](docs/window.md) gives the precise action
allowance for a requested accuracy. A common modulus of accumulated
action supplies that scale. Failure of finite memory at fixed accuracy
forces some original runs to spend a definite amount of action in
arbitrarily short intervals.

The [limit theorem](docs/window.md#a-limit-at-a-fixed-horizon) needs
convergence for each fixed replay. Run `python3 -B examples/clock_gap.py`
to see why asking for uniformity over kicks can be too strong when
rounding the insertion time.

## Does a continuous force give the same replay?

**Yes, given a regular solution before and after the jump.** Integrate
a continuous projected $H^5$ force over each cell and deliver its impulse
at the right endpoint. Insert one extra kick at the exact requested time.
Even when the jump falls inside a cell, [the fresh terminal reading](docs/continuous.md)
converges with error at most a constant times the maximum cell length.
The constant can depend on the chosen intervention.

This verifies all three inputs to the limit theorem. With the common
action modulus and reserve, [one finite message](docs/continuous.md#a-message-before-the-question)
works for every late intervention admitting a regular continuation.

Run `python3 -B examples/forced_replay.py` to compare mesh replays
with a continuously sustained shear. The jump lies strictly inside
a cell on every displayed grid.

## See it happen

Run these from the repository root with Python 3.6 or later. They use
only the standard library.

```sh
python3 -B examples/shear.py
python3 -B examples/action_loop.py
```

A heat shear coasts for $1/8$ of a time unit. One kick restores its initial
velocity exactly, yet $Q$ falls from $0.60653066$ to $0.54302517$.
The script checks this loss, then repeats the experiment with finer kicks.
[The calculation](examples/README.md) explains how the limiting force holds
the velocity still while the discount keeps falling.

The second example squeezes [three kicks](docs/action-loop.md) into
an arbitrarily short time. They return the field to rest with zero net
impulse, yet the action stays at $1/192$. Put those same kicks at one
clock and the action is zero. The terminal $G$ is one in both cases.
The discounted readings are $e^{-1/192}$ and one.

Two further experiments from Claude Opus's mathematical review probe
what the limiting force can miss.

| Run | What to look for |
| --- | --- |
| `python3 -B examples/dipole.py` | [Opposite kicks](docs/dipole.md) change the limiting price and $Q$ on the stationary shear. |
| `python3 -B examples/phase.py` | [A change of phase](docs/phase.md) changes the surviving low mode at the same concentrated action. The script checks the asymptotics numerically. |

## Check the proofs

With Git and [Elan](https://github.com/leanprover/elan) installed, run
these commands from the root. The first fetches dependencies and the
Mathlib cache. The second compiles the required Toromi modules, the
library and the two Lean examples. Subsequent builds need only `lake build`.

```sh
lake update
LEAN_NUM_THREADS=2 lake build
```

The project pins Lean 4.33.1 and Toromi's [Lean package at `21497d2`](https://github.com/Protonk/toromi/tree/21497d2c5f175259ac7baea1776362e619e45592/formal).
Lake uses its own checkout under `.lake/`. No sibling repository is required.
Use `import APulso` for the library. Import either example by its module name.
The names below are in the `APulso` namespace.

| Start here | What Lean checks |
| --- | --- |
| [Pulse.lean](APulso/Pulse.lean) | `History.balance` sums signed jumps. `History.variation_le_cost` bounds their total variation. |
| [Budget.lean](APulso/Budget.lean) | `History.switchOff` bounds the unforced tail. `ForcedOn.increment` and `ForcedOn.switchOff` work along a supplied regular path. |
| [Limits.lean](APulso/Limits.lean) | Given converging endpoints with positive limiting $G$, `History.tendsto_iff_action` relates convergence of $Q$ to convergence of action. `History.limit_bound` uses the limiting price. |
| [RestoreShear.lean](examples/RestoreShear.lean) | `Example.restore` and `Example.stationary` check one restoration and the limiting forced equation. `Example.edited_shear_tendsto` gives the exact limit after a jump. |
| [Response.lean](APulso/Response.lean) and [Observation.lean](APulso/Observation.lean) | `History.future_eq_iff` characterizes future agreement. `History.recover_iff` gives the criterion for recovering earlier facts. |
| [Shear.lean](APulso/Shear.lean) and [ShearHistory.lean](APulso/ShearHistory.lean) | `Shear.wave_flow` identifies the full unforced field. `Shear.execute` realizes a whole schedule. |
| [ActionLoop.lean](examples/ActionLoop.lean) | `Example.loop` and `Example.short_loop` check the three-kick histories. |
| [Repair.lean](APulso/Repair.lean) | `DoubleLoop.recover_iff` and `estimate_iff` give the exact and approximate answers possible after withholding a kick. |
| [Menu.lean](APulso/Menu.lean) | `Loops.menu_iff` gives the exact number of bits. `Loops.short_comparisons` puts the obstruction inside arbitrary time and action ceilings. |
| [Accuracy.lean](APulso/Accuracy.lean) | `approxWithBits_iff` characterizes which histories can share a message. |
| [Payoff.lean](APulso/Payoff.lean) | `payoff_lipschitz` and `payoff_residual` allow an arbitrary common continuation. |
| [Transport.lean](APulso/Transport.lean) and [Drift.lean](APulso/Drift.lean) | `commute_coast_param` moves an insertion past one coast. `History.insertedQ_displacement` compares any two cuts. |
| [Clock.lean](APulso/Clock.lean) | `History.insertion_memory` proves the fixed-accuracy bound. `History.clock_memory` needs only a time bin with the message. |
| [ShearAccuracy.lean](APulso/ShearAccuracy.lean) | `Shear.lossFrom_accuracy` gives a width independent of shear frequency and duration. |
| [Catalogue.lean](APulso/Catalogue.lean) | `History.catalogue_memory` allows a late choice of kick given a finite set of sufficiently close representatives. |
| [Heat.lean](APulso/Heat.lean) and [Modes.lean](APulso/Modes.lean) | `ForcedOn.identify` determines an exact coast by cancellation tests. `Modes.pair_advection` checks the two-wave reduction. |
| [Return.lean](APulso/Return.lean) and [DirectionalReply.lean](APulso/DirectionalReply.lean) | `Modes.turn_record` gives identical public records. `Modes.opposite` separates the edited answers. |
| [LateKick.lean](APulso/LateKick.lean) | `Modes.table_iff` gives the exact width for a direction table. `Modes.no_uniform_memory` and `Modes.no_decision_memory` rule out bounded messages over the kick ball. `Modes.fresh` identifies the common edited endpoint for each column. |
| [Interaction.lean](APulso/Interaction.lean) and [Resonance.lean](APulso/Resonance.lean) | `Wave.interaction` computes both projected sine waves. `Modes.resonance_same` isolates the low frequency. |
| [Approximation.lean](APulso/Approximation.lean) and [Wait.lean](APulso/Wait.lean) | `Transfer.forced` certifies the residual of a reference path. `ForcedOn.fresh_wait` controls the actual switch-off reading after any further unforced wait. |
| [Terminal.lean](APulso/Terminal.lean) | `Modes.terminal_table` separates the edited answers. `Modes.no_terminal_decision` covers a single threshold question. `Modes.fresh_scale` pairs the fine and coarse bounds for $G$. |
| [Distance.lean](APulso/Distance.lean) and [Coarse.lean](APulso/Coarse.lean) | `History.edit_distance` bounds the change in terminal velocity. `History.quadratic_edit` and `Modes.coarse_memory` give the upper bound at rest. |
| [WindowMemory.lean](APulso/WindowMemory.lean) and [Concentration.lean](APulso/Concentration.lean) | `History.controlled_memory` answers every late kick and mark. `History.concentration_of_no_memory` proves the necessity of concentration for failure. |
| [Physical.lean](APulso/Physical.lean) and [ClockGap.lean](APulso/ClockGap.lean) | `physical_reader` allows arbitrary times. `Modes.clock_gap` quantifies the error of rounding to the terminal time. |
| [Pointwise.lean](APulso/Pointwise.lean) | `limit_reader` passes the result to pointwise limits of the edited answers given convergence of the original endpoint and action. |
| [Primitive.lean](APulso/Primitive.lean) and [MeshBudget.lean](APulso/MeshBudget.lean) | `Primitive.increment` identifies the integrated force in every row. `Mesh.replay_budget` realizes every partition under the integrated budget. |
| [Track.lean](APulso/Track.lean) and [EditedMesh.lean](APulso/EditedMesh.lean) | `Tracks.append` composes joint velocity and discount estimates. `Mesh.straddling` handles the cell containing the jump. |
| [MeshLimit.lean](APulso/MeshLimit.lean) and [Observations.lean](APulso/Observations.lean) | `Mesh.edited_tendsto` proves convergence of fresh readings. `Mesh.replay_tendsto` also gives the terminal field and action. `Mesh.observations` covers the original action at every clock. |
| [ContinuousMemory.lean](APulso/ContinuousMemory.lean) | `continuous_reader` serves all regular replays with one word per continuously forced run. |

To inspect the statements and axioms, run

```sh
lake env lean --stdin <<'EOF'
import ActionLoop
import RestoreShear
#check APulso.History.balance
#check APulso.History.switchOff
#check APulso.Example.short_loop
#check APulso.History.recover_iff
#check APulso.Loops.menu_iff
#check APulso.Loops.short_comparisons
#check APulso.History.clock_memory
#check APulso.History.insertion_memory
#check APulso.History.catalogue_memory
#check APulso.Modes.table_iff
#check APulso.Modes.no_uniform_memory
#check APulso.Modes.no_decision_memory
#check APulso.Modes.fresh
#check APulso.Modes.terminal_table
#check APulso.Modes.fresh_scale
#check APulso.Modes.no_terminal_memory
#check APulso.History.edit_distance
#check APulso.History.window_memory
#check APulso.History.controlled_memory
#check APulso.History.concentration_of_no_memory
#check APulso.physical_reader
#check APulso.Modes.clock_gap
#check APulso.limit_reader
#check APulso.Mesh.track_edited
#check APulso.Mesh.edited_tendsto
#check APulso.Mesh.replay_tendsto
#check APulso.continuous_reader
#check APulso.Example.edited_shear_tendsto
#print axioms APulso.History.switchOff
#print axioms APulso.Example.short_loop
#print axioms APulso.Loops.short_comparisons
#print axioms APulso.History.insertion_memory
#print axioms APulso.Shear.lossFrom_accuracy
#print axioms APulso.History.catalogue_memory
#print axioms APulso.Modes.no_joint_memory
#print axioms APulso.Modes.no_decision_memory
#print axioms APulso.Modes.fresh
#print axioms APulso.Modes.fresh_scale
#print axioms APulso.Modes.example_wait
#print axioms APulso.Modes.no_terminal_decision
#print axioms APulso.History.controlled_memory
#print axioms APulso.Modes.return_concentration
#print axioms APulso.Modes.clock_gap
#print axioms APulso.limit_reader
#print axioms APulso.Mesh.edited_tendsto
#print axioms APulso.Mesh.replay_tendsto
#print axioms APulso.continuous_reader
#print axioms APulso.Example.edited_shear_tendsto
EOF
```

These proofs use only `propext`, `Classical.choice` and `Quot.sound`.
To replay the project declarations in the Lean kernel, run
`lake env leanchecker -v APulso RestoreShear ActionLoop`.

## Next questions

Can we [construct the required regular paths](docs/continuous.md#what-remains)
from the continuous force and the strict budget alone? Start with the
[common $\dot H^3$ bound](docs/cells.md#a-bound-common-to-all-partitions)
for all partitions.

How much can a short burst change the velocity for a given amount of
concentrated action? Start with the [low Fourier row](docs/phase.md#the-surviving-mode)
and the [bound on nonlinear transfer](docs/switch-off.md#next-question).
