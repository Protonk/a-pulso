# a-pulso

**At any instant in a forced Navier–Stokes evolution, what would happen if we turned the force off?**

[**Watch Two threads**](https://protonk.github.io/a-pulso/) · [**Read the paper**](paper/A-PULSO.pdf) · [Editable manuscript](paper/A-PULSO.md) · [Proof guide and PDF build](paper/README.md)

The paper has three independent starting points.

- **§1. The Navier–Stokes problem and proof.** From a single kick to
  continuous forcing, memory after erasure and the motion of two
  particles. Some consecutive steps share a page. Each has its own
  number and title in [the Lean statements](paper/Check.lean).
- **§2. Demonstration and library.** Follow the lights in the film,
  then locate the theorems about their speeds.
- **§3. Methodology and replication.** Build the library, verify a
  claim or reproduce the demonstration.

§0 gives the reading order and §4 the sources. For a short route into
the proof, try [one step at a time](paper/onboarding/). The abstract
and methodology remain **TBD**.

## Two threads

[Play the film](https://protonk.github.io/a-pulso/). At the pause, give
both fluids the same push. Look along the push and then from above.
After switch-off, try cutting the drives at the push instead.

[The proof](APulso/ThreadMarkers.lean) follows the two lights on the
blue thread. Keep the drives until $t=1$. On an open interval about
switch-off the original trough rises faster than one unit per unit time
and the original crest falls just as fast. Gold stays in the horizontal
plane from switch-off onward. Both flows arrive, with strictly ordered,
positive fresh readings. [Cut at the push](APulso/TwoThreads.lean) and
both flows have the same velocity. Their common reading is $e^{-8}$ at
the push and $e^{-8/e}$ at the old finish.

[One row suffices](APulso/ThreadSeparation.lean). For a kick of four,
$19(H-s)^2<8$ and a profile nonnegative on $[s,H]$ and positive somewhere
on $[s,H)$, the real vertical coefficient at $(1,0,0)$ ends strictly below
its original value. If the original wave ends at rest, the edited
field therefore differs from the bare horizontal shear.
[Three tests](APulso/TwoThreads.lean) characterize exact return to that
shear even when the profile changes sign.

**What if we kept only the speeds?** In §1.10 the earlier blue
profile is unknown. To recover the replay positions from exact
vertical speeds on $-\pi/2<r<\pi/2$ throughout the replay,
we need just one number, the displacement of label zero before the push.
[One lifted height](APulso/ThreadHistory.lean) at any replay time
fixes it if $\cos r\ne0$. Without a turn count,
[two exact positions](APulso/ThreadTurns.lean) at $0$ and
$\pi/4$ suffice. If the earlier displacement is unrestricted, any
positive tolerance in the second reading can hide arbitrarily many
turns. With a known displacement bound, [one carefully placed
marker](APulso/ThreadRange.lean) gives stable recovery even without
a turn count. The published film fixes the profile in advance.

The figure is a numerical illustration. Run
`uv run --script examples/two_threads/build.py` for the refinement check.
With Node 22.7 or later, `node examples/two_threads/playback.mjs`
checks the [camera orientation](site/threads.js), interpolated heights
and one-sided speeds against the [stored motion](examples/two_threads/build.py).
To preview the page, run `python3 -m http.server --directory site`.
[The Pages workflow](.github/workflows/pages.yml) adds the paper from the
same revision to the published site.

## Playing a flow back to itself

Can an exact recording stand in for part of the fluid after a kick?
In §1.11 the unforced shear $A\cos(2y)e_x$ receives a kick
$\varepsilon\cos x\,e_y$. Let the whole fluid move, or prescribe
the unedited motion of every row with transverse frequency
$2$ modulo $4$, including the shear.
The kicked wave starts with the same amplitude and rate in both.

The kick [creates two new pairs of rows](APulso/TripExperiment.lean) in the
other part of the fluid. Their [contribution back to the
kick](APulso/TripReturn.lean) starts at zero with derivative
$3A^2\varepsilon/10$. For either sign of each nonzero input, the
live amplitude keeps its sign and [beats playback in magnitude at
every positive time](APulso/TripComparison.lean).

At $A=20$ and $0<|\varepsilon|\le10^{-3}$, [the live wave gains
more than ten percent](APulso/TripBounds.lean) by $t=1/8$ while
playback retains only $e^{-1/8}$ of the opening amplitude.
Both experiments reach the date. The comparison concerns one wave.
It gives no ordering of fresh readings for the combined fields.

## The switch-off reading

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
[The original flow as the environment for a kick](docs/background.md)
gives the continuous theory and its Lean proofs.

## Did the run reach the horizon?

A forced run has to reach $H$ before we can ask about switching off
there. [Two terminal tests](docs/background.md#two-questions-at-the-horizon)
keep the distinction explicit. The first returns the discount on
attainment and zero otherwise. The second returns the discounted $G$
on attainment and zero otherwise. This second answer is positive
exactly when the run reaches $H$ **and** the unforced future there is global.

For a continuous projected $\dot H^5$ force, a strict integrated budget
constructs the original regular path and every replay in the allowed
kick ball. Given the original path $u$, a different test suffices.
Insert a kick $d$ at time $\tau$ and keep applying the same force.
A unique replay reaches $H$ whenever

$$
3W_{-1}(d)<\exp\left(-\int_\tau^H W_0(u(t))^2\,dt\right).
$$

Only the original action **after the kick** enters this test. What the
kick actually does depends on the signed velocity. Run
`python3 -B examples/background.py` for two stationary shears with
identical action and $G$. The same kick sends a new Fourier row in
opposite directions.

## Can the difference survive a return to rest?

**Yes, even in fresh terminal $G$.** [Rotate a vertical wave](docs/nine.md)
and insert the same horizontal shear halfway through each run. The
unedited runs return to rest with matching action and switch-off profiles.
One edited run carries a vertical wave home. A single Fourier row
certifies its presence and a planar comparison theorem gives strict
order of the two fresh readings.

[Why do the replays exist?](APulso/VerticalScale.lean) Above a global
planar coast, any vertical input and continuous vertical force can be
scaled down together until the budget applies. The difference equation
is linear in that vertical part. Restoring its amplitude gives arrival
and a global switch-off future for the original inputs.

The forces can even vanish through the kick and have zero net impulse
after it. Run `python3 -B examples/nine.py` for all three examples.

## Can a signal vanish after it has moved something else?

**Yes.** [After the signal returns to zero](docs/signal-return.md)
follows a wave into two other Fourier rows. One fixed profile erases
the direct heat response. For each sufficiently small nonzero kick,
we can also choose a profile that erases both actual driven rows at
the horizon. The fresh readings still differ.

Keep the whole signed measurement through the replay and, within the
transverse family, it identifies the original amplitude at every clock.
Run `python3 -B examples/signal_return.py` to see the difference between
the peak measurement and what comes home.

## Can the flow bring the signal back on its own?

**Yes.** [Close the original frequency as well](docs/return-rate.md).
An initially empty second row, absent from the force and the kick,
survives. Its interaction with the remaining wind gives the entire
initial slope of the returning signal after switch-off. For a prescribed
small signed slope $D$, the necessary and sufficient replay action in
this family is of order $\sqrt{|D|}$.

[The Lean construction](APulso/ReturnRate.lean) prescribes either the
stored row or the slope. Run `python3 -B examples/return_rate.py` to
compare the predicted slope with a short unforced coast.

## One clock and many kicks

Fix the transverse profile and read only the signed test at the
horizon. [Vary the kick amplitude](docs/one-clock.md) from run to
run. Each odd power gives a new, independent linear measurement.
Every finite list of small kicks can miss a nonzero pulse. A sequence
of nonzero amplitudes approaching zero separates any two profiles
whose difference begins on one side of zero, even if they cross
arbitrarily often later.

Run `python3 -B examples/one_clock.py` for a pulse whose first
surviving term is seventh order. [The first-room experiment](docs/first-room.md)
shows how a whole family of terminal interventions can instead lose
the same information at every setting.

## Does a short coast reveal more?

**One prescribed kick per delay suffices.** On trial $n$ use amplitude
$e^{-n}$ at the fixed intervention time, switch off at $H$, then read
the signed test once at $H+1/n$. For any two distinct $C^1$ transverse
profiles since the kick, every sufficiently large trial separates them.
[Read once after switch-off](docs/coast-record.md) proves this in Lean.
It also shows that a family of **full terminal velocities at $H$**
already identifies the profile. The signed test at $H$ alone remains open.

Can one **fixed** kick miss the entire terminal vertical field?
[Yes, with a signed profile](APulso/EraseReturn.lean). The proof in §1.9 ends
with a second experiment. Start from rest, give the push of four at
time zero, and fix any sufficiently late release. In both orientations
the full velocity from release onward is exactly the same horizontal
shear. The particle starting at the origin ends below its starting
plane in blue and above it in gold. **Choose the gap after fixing the
dates.** Any positive gap in lifted heights is possible. A gap of one
is visible even modulo the period.

[Two pulses](docs/signed-profile.md) explain how this works. Delaying
one by $d$ leaves a displacement of order $e^{-d}$ and an original
wave remainder of order $e^{-2d}$. The proof uses every Fourier row.
Run `uv run --script examples/two_threads/signed.py` for the separate
finite experiment on a half-unit interval.

## Can the flow itself lose information?

With one prescribed force, regular solutions that meet must have agreed
all along. A force computed from the current state can instead bring
distinct paths together, even under a forward-unique rule.

[Replay the same pair of histories](docs/information-loss.md) with
the same transverse kicks. Keeping the recorded commands separates
the two histories. A controller designed to cancel advection makes
their velocities and discounts agree at the horizon for **every**
transverse kick amplitude. Tilt the kick slightly and a difference
can survive in the discount alone.

Run `python3 -B examples/switch_record.py` for both experiments.

## What if the controller leaves transport alone?

**The sign comes back through another mode.** Keep only the force
along the original shear. With the same small transverse kick, two
opposite shears now reach zero amplitude together *before* the
unedited merger. They cross and exchange signs. The two forces vanish
at the crossing, and the signs still reverse if we disconnect the
controller at that instant.

The signed mode that proves the fields differ also supplies the term
that drives the reversal. The two action profiles and fresh $G$
profiles agree all along. [Switch off at the crossing](docs/reversal.md)
gives the theorem, the construction of both replays, and a necessary
condition for a first merger at any kick size.

Run `python3 -B examples/reversal.py` to estimate how early they cross.
[Lean checks the example](APulso/ReversalExample.lean) with a kick of
$1/128$.

## Can every slice look still before a wave?

**Yes. One fixed pair of flows fools every time derivative at once.**
[Two motions in one flow](docs/two-strips.md) puts a horizontal
current and a vertical oscillation in separate strips. Diffusion
brings them together. A single horizontal sine kick at release
distinguishes their signs in the first derivative.

[Which way does it reach zero?](docs/which-way.md) gives a passive
test as well. One sufficiently accurate observation above a threshold
set by the clock and budget certifies the direction for the rest of
the coast. The meter can later lose the signal entirely. Run
`python3 -B examples/which_way.py` for a numerical illustration.

The earlier [finite experiment](docs/moment.md) has an explicit
signal threshold chosen before the number of derivatives.

Two regular flows start at rest. Their mean velocities across every
section perpendicular to $x$ stay zero until the same release clock.
The continuous forces have reached zero there. Throughout a fixed
later interval, pairing the vertical velocity with $\sin x$ gives
opposite signs and a fixed lower bound on magnitude. The coasts
have identical action and fresh $G$ at every date.

[The moment of apparent stillness](docs/moment.md) explains why a
single transporting cosine gives a reliable warning and how several
can cancel that warning. A common modulus of accumulated action still
allows the example. Run `python3 -B examples/still.py` with Python 3.8
or later to check the cancellations in exact arithmetic.

## When neither lamp ever lights

If $L=\lim e^tS(t)=0$, can the signed reading keep reversing?
[One release and many releases](docs/late-sign.md) give different answers.
For a fixed global regular coast a nontrivial reading eventually keeps
one sign. The Lean proof states the classical expansion and analytic
continuation it needs as hypotheses.

**Fix both the wind and the exact dates.** Under any positive budget
one horizontal sine wind works for every finite list of distinct
positive dates, however late. On the first $m+1$ odd vertical modes,
any $m+1$ such readings identify the initial profile. If we already
know the limiting amplitude $L$, then $m$ readings suffice. Conversely
we can keep $L=0$ and prescribe all $m$ readings up to one common scale.
Only the vertical coefficients change with the target. For $m\ge1$,
even alternating signs are impossible with just the first $m$ odd modes.

[One wind and exact dates](docs/exact-dates.md) proves when we can fix
the scale too. [When the dates become one](docs/coalescing.md)
shows that at $T+h s_i$ with $T>0$ and fixed distinct offsets, the
supremum of the common scales is of order $h^{m-1}$. At $T$ itself,
the value and derivatives through order $m$ identify the profile
without waiting for $L$. Knowing $L$ saves the last derivative.
Without it, [any $m$ prescribed derivative readings](APulso/DateIdentification.lean)
can miss a nonzero profile within budget. Run `python3 -B examples/exact_dates.py` to see
two and three dates coalesce. The earlier `python3 -B examples/late_sign.py`
gives exact bounds on a three-tone reversal with a different wind.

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
$r^2/100000$ in $G$ for every kick in that budget. This remains
true at [any fixed horizon](APulso/FixedHorizon.lean) if the fluid
may wait at rest before the first kick.

We can even [fix both dates](APulso/FixedClocks.lean) before choosing
the message width. At any $0<\tau<H$ no finite width guarantees error
$r^2 e^{-4(H-\tau)}/100000$ for every allowed kick at $\tau$.
At $\tau=H$ the known endpoint $b$ gives the exact answer $G(b+d)$.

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

**Yes on an attained replay.** Integrate the force over each cell and
deliver its impulse at the right endpoint. Insert one extra kick at
the exact requested time. Even inside a cell, the [fresh terminal
reading](docs/continuous.md) converges with error at most a constant
times the maximum cell length. The constant can depend on the edit.

For [discounted answers](docs/continuous.md#discounted-questions-without-an-existence-assumption),
no existence or budget premise is needed. For each fixed intervention
the convergence is uniform over every finite program appended after $H$,
using the zero extension at failure.

With the common action modulus and reserve, [one finite message](docs/continuous.md#a-message-before-the-question)
works for every allowed late intervention. Common $\dot H^3$ bounds
on the initial velocities and forces supply the modulus.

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

To follow the paper in order, use the [statement guide](paper/README.md)
and run

```sh
lake build Toromi.LifetimeLatticeBound
lake env lean -DwarningAsError=true paper/Check.lean
```

The project pins Lean 4.33.1 and Toromi's [Lean package at `21497d2`](https://github.com/Protonk/toromi/tree/21497d2c5f175259ac7baea1776362e619e45592/formal).
Lake uses its own checkout under `.lake/`. No sibling repository is required.
Use `import APulso` for the library. Import either example by its module name.
The names below are in the `APulso` namespace.

| Start here | What Lean checks |
| --- | --- |
| [Pulse.lean](APulso/Pulse.lean) | `History.balance` sums signed jumps. `History.variation_le_cost` bounds their total variation. |
| [Budget.lean](APulso/Budget.lean) | `History.switchOff` bounds the unforced tail. `ForcedOn.increment` and `ForcedOn.switchOff` work along a supplied regular path. |
| [ScheduleBudget.lean](APulso/ScheduleBudget.lean) | `schedule_of_budget` constructs a history with all the prescribed kicks and nonnegative coast lengths under a strict advance budget. |
| [Limits.lean](APulso/Limits.lean) | Given converging endpoints with positive limiting $G$, `History.tendsto_iff_action` relates convergence of $Q$ to convergence of action. `History.limit_bound` uses the limiting price. |
| [RestoreShear.lean](examples/RestoreShear.lean) | `Example.restore` and `Example.stationary` check one restoration and the limiting forced equation. `Example.edited_shear_tendsto` gives the exact limit after a jump. |
| [Response.lean](APulso/Response.lean) and [Observation.lean](APulso/Observation.lean) | `History.future_eq_iff` characterizes future agreement. `History.recover_iff` gives the criterion for recovering earlier facts. |
| [Shear.lean](APulso/Shear.lean) and [ShearHistory.lean](APulso/ShearHistory.lean) | `Shear.wave_flow` identifies the full unforced field. `Shear.execute` realizes a whole schedule. |
| [ActionLoop.lean](examples/ActionLoop.lean) | `Example.loop` and `Example.short_loop` check the three-kick histories. |
| [Repair.lean](APulso/Repair.lean) | `DoubleLoop.recover_iff` and `estimate_iff` give the exact and approximate answers possible after withholding a kick. |
| [Menu.lean](APulso/Menu.lean) | `Loops.menu_iff` gives the exact number of bits. `Loops.short_comparisons` puts the obstruction inside arbitrary time and action ceilings. |
| [Accuracy.lean](APulso/Accuracy.lean) | `approxWithBits_iff` characterizes which histories can share a message. |
| [Payoff.lean](APulso/Payoff.lean) and [TrackCoast.lean](APulso/TrackCoast.lean) | `StableTest.coast_residual` compares any stable terminal test. `ForcedOn.coast_of_residual` certifies arrival and controls the final velocity and discount. `payoff_residual` specializes the comparison to a common continuation. |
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
| [CommonForce.lean](APulso/CommonForce.lean) and [Disturbance.lean](APulso/Disturbance.lean) | `Arc.compare` bounds discount and velocity together. `Arc.disturbance_iff` gives the equation on a background. |
| [LocalForced.lean](APulso/LocalForced.lean) and [H3Limit.lean](APulso/H3Limit.lean) | `forced_local` supplies a common restart time. `Arc.h3_paid` controls the Sobolev norm with the discount. |
| [Intrinsic.lean](APulso/Intrinsic.lean) and [Background.lean](APulso/Background.lean) | `Arc.response` constructs the disturbance. `Background.witness` separates the signed responses. |
| [Signal.lean](APulso/Signal.lean) and [DrivenRows.lean](APulso/DrivenRows.lean) | `Nine.test_accuracy` bounds the error of the direct response including all feedback. |
| [PlanarReading.lean](APulso/PlanarReading.lean) and [ReadingOrder.lean](APulso/ReadingOrder.lean) | `observable_lt_of_planar` strictly orders fresh readings from opening data. `observable_gap_of_wiener` retains a finite action gap. |
| [Nine.lean](APulso/Nine.lean) and [Balanced.lean](APulso/Balanced.lean) | `Nine.pulse_separation` and `Nine.balanced_separation` exhibit attained replays with strictly different positive fresh readings. |
| [NineRecord.lean](APulso/NineRecord.lean) | `Nine.no_reader` rules out exact recovery even with the signed suffix impulse and the entire prefix. |
| [ReturnSignal.lean](APulso/ReturnSignal.lean) and [ReturnLimit.lean](APulso/ReturnLimit.lean) | `Nine.return_identity` gives the exact integral of the measured signal. `Nine.return_limit` and `Nine.side_limit` identify two second-order responses. |
| [ReceivingRows.lean](APulso/ReceivingRows.lean) and [SignalReturn.lean](APulso/SignalReturn.lean) | `Nine.returnPulse_separation` fixes the profile first. `Nine.simultaneous_return` cancels the direct and measured signals for a given kick. |
| [OneClock.lean](APulso/OneClock.lean) and [FirstDifference.lean](APulso/FirstDifference.lean) | `Nine.one_clock_iff` characterizes equality on accumulating amplitudes. `Nine.first_difference` separates profiles with a one-sided start to their difference. |
| [FiniteKicks.lean](APulso/FiniteKicks.lean) and [IndependentOrders.lean](APulso/IndependentOrders.lean) | `Nine.Pulse.miss_finite_tests` cancels any finite menu in a common small range. `Nine.Pulse.independent_orders` proves linear independence on bounded pulses. |
| [CoastTrace.lean](APulso/CoastTrace.lean) and [CoastMoments.lean](APulso/CoastMoments.lean) | `Nine.coast_moment_of_finite_trace` recovers one earlier moment from finitely many coefficient traces. |
| [EraseSeries.lean](APulso/EraseSeries.lean), [EraseSignal.lean](APulso/EraseSignal.lean) and [EraseReturn.lean](APulso/EraseReturn.lean) | `Erase.Seed.recursion` descends the infinite row system. `Erase.opposite` separates two material readings. `Erase.two_pulses` closes both velocities with a prescribed gap between the particles. |
| [CoastReplay.lean](APulso/CoastReplay.lean) and [CoastRecord.lean](APulso/CoastRecord.lean) | `Nine.small_afterOff` supplies actual replays. `Nine.terminal_state_iff` identifies a profile from the family of full terminal velocities. |
| [CoastSchedule.lean](APulso/CoastSchedule.lean) | `Nine.delayed_record_iff` gives exact identification with one predetermined amplitude per delay. |
| [LossBarrier.lean](APulso/LossBarrier.lean) and [LossArc.lean](APulso/LossArc.lean) | `Arc.backward_unique` rules out a merger with a common prescribed force. `Arc.collision_cost` gives a necessary condition for merger. |
| [LossTransport.lean](APulso/LossTransport.lean) and [LossPrecision.lean](APulso/LossPrecision.lean) | `History.events_backward` identifies the start from the signed schedule and endpoint. `Shear.coast_fading` exhibits loss of precision. |
| [FeedbackReplay.lean](APulso/FeedbackReplay.lean) and [LiveTilt.lean](APulso/LiveTilt.lean) | `Feedback.recorded_vs_live` compares recorded commands to a live controller. `Feedback.Live.tilt_iff` and `tilt_weight_iff` locate the two thresholds for tilted kicks. |
| [DriftSolution.lean](APulso/DriftSolution.lean) and [TransportLoop.lean](APulso/TransportLoop.lean) | `Feedback.drift_solution` solves the scalar problem. `Feedback.Reserve.evolve` closes the loop and certifies positive fresh readings. |
| [EraseUnique.lean](APulso/EraseUnique.lean) and [EraseMeeting.lean](APulso/EraseMeeting.lean) | `Feedback.Evolves.unique` gives forward uniqueness, and `first_contact_silent` requires a joint zero at a merger. |
| [Reversal.lean](APulso/Reversal.lean) and [CrossingCoast.lean](APulso/CrossingCoast.lean) | `Feedback.reversal` gives the common crossing and equal scalar records. `Feedback.Reversal.switch` cuts the force at the crossing. |
| [StillExample.lean](APulso/StillExample.lean) and [WarningCoast.lean](APulso/WarningCoast.lean) | `Slice.still_example` delays the first derivative that detects a wave. `Slice.uniform_warning` bounds the later signal for a single transporting cosine. |
| [ClusterLimit.lean](APulso/ClusterLimit.lean) and [FixedWave.lean](APulso/FixedWave.lean) | `Slice.Cluster.entry_limit` gives the limiting matrix. `Slice.fixed_wave` cancels the exact derivatives while preserving a signal on a fixed interval. |
| [InteriorMoment.lean](APulso/InteriorMoment.lean) and [MomentAction.lean](APulso/MomentAction.lean) | `Slice.interior_wave` places the moment inside a continuous forced history. `Slice.common_windows` keeps one action modulus across unbounded orders. |
| [Separate.lean](APulso/Separate.lean) and [DisjointProfiles.lean](APulso/DisjointProfiles.lean) | `Slice.Current.heat_jet` identifies the release derivatives. `Slice.CircleData.caps_apart` supplies two explicit profiles. |
| [OverlapLimit.lean](APulso/OverlapLimit.lean) and [InfiniteMoment.lean](APulso/InfiniteMoment.lean) | `Slice.Band.sine_limit` computes the quadratic response. `Slice.persistent_moment` keeps one pair for all orders and a whole late interval. |
| [CoastSign.lean](APulso/CoastSign.lean), [Peg.lean](APulso/Peg.lean) and [WhichWay.lean](APulso/WhichWay.lean) | `SlowMode.lamp` turns a single noisy reading into a certificate. `Slice.which_way` proves that both directions can be recorded before a meter loses them. |
| [SecondRate.lean](APulso/SecondRate.lean) and [TurnCost.lean](APulso/TurnCost.lean) | `SlowMode.second_remainder` improves the energy envelope. `SlowMode.turn_count` bounds reversals above a chosen threshold. |
| [LateSign.lean](APulso/LateSign.lean) and [LateDomain.lean](APulso/LateDomain.lean) | `SlowMode.late_sign_of_zero_amplitude` gives a first surviving term and eventual sign under explicit analytic hypotheses. |
| [LateClock.lean](APulso/LateClock.lean) and [LateOneWind.lean](APulso/LateOneWind.lean) | `Slice.Late.clock` prescribes exact dates in arithmetic progression. `Slice.Late.one_wind` fixes one wind for arbitrary windows. |
| [RowMatch.lean](APulso/RowMatch.lean) and [SineZeros.lean](APulso/SineZeros.lean) | `Slice.Exact.Frame.transfer` turns a stationary coefficient into a zero of the next fit. `Slice.Exact.zero_test` counts positive zeros of the full current. |
| [ExactDates.lean](APulso/ExactDates.lean), [ReleasePrice.lean](APulso/ReleasePrice.lean) and [OddCount.lean](APulso/OddCount.lean) | `Slice.Late.identify_exact` and `Slice.Late.explicit_dates` give recovery and prescription. `Slice.Late.too_few` proves sharpness for alternating signs. |
| [ExactScale.lean](APulso/ExactScale.lean) and [ScaleBounds.lean](APulso/ScaleBounds.lean) | `Slice.Late.scale_iff` characterizes schedules sharing one scale. `SlowMode.scale_turn` bounds its size for opposite readings. |
| [DateIdentification.lean](APulso/DateIdentification.lean) and [DateJet.lean](APulso/DateJet.lean) | `Slice.Late.identify_mixed` permits any mix of dates and successive derivatives. `Slice.Late.jet_det` gives the invertible table at one instant. |
| [DateRelease.lean](APulso/DateRelease.lean) and [DateScale.lean](APulso/DateScale.lean) | `Slice.Late.design_coordinates` identifies the limiting direction. `Slice.Late.scale_order` proves the sharp power of the spacing. |
| [SignalHistory.lean](APulso/SignalHistory.lean) and [SignalRecord.lean](APulso/SignalRecord.lean) | `Nine.test_history_iff` recovers the transverse profile from the trace. `Nine.no_reader_with_rows` proves terminal measurements can miss the edited fresh reading. |
| [ForceBudget.lean](APulso/ForceBudget.lean) and [ForceMemory.lean](APulso/ForceMemory.lean) | `replays_of_budget` supplies the original path and all allowed replays. `reader_of_budget` gives finite memory from uniform bounds on the inputs. |
| [ForcedValue.lean](APulso/ForcedValue.lean) and [Tests.lean](APulso/Tests.lean) | `forcedValue_peak` detects attainment by terminal probes. `StableTest.edit_bound` prices an edit even at failure. |
| [MeshValue.lean](APulso/MeshValue.lean) | `Mesh.edited_uniform` proves convergence of discounted responses uniformly over finite continuations. |
| [PlanarCoast.lean](APulso/PlanarCoast.lean) and [TripExperiment.lean](APulso/TripExperiment.lean) | `Planar.global` gives global continuation. `Trip.early_return` detects the return before the kicked wave recovers. `Trip.live_vs_recorded` compares the two receiving fields. |
| [TripBalance.lean](APulso/TripBalance.lean) and [TripBounds.lean](APulso/TripBounds.lean) | `Trip.weighted_strict` remembers a visit to a higher shell. `Trip.amplification` proves a gain at a fixed date for finite kicks. |

To inspect the statements and axioms, run

```sh
lake env lean --stdin <<'EOF'
import ActionLoop
import RestoreShear
#check APulso.History.balance
#check APulso.History.switchOff
#check APulso.Example.short_loop
#check APulso.Erase.two_pulses
#check APulso.Erase.Separation.coast
#print axioms APulso.Erase.unit_gap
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
#check APulso.Arc.response
#check APulso.Disturbance.unique
#check APulso.replays_of_budget
#check APulso.reader_of_budget
#check APulso.forcedValue_pos_iff
#check APulso.forcedSwitchOff_pos_iff
#check APulso.forcedValue_peak
#check APulso.StableTest.edit_bound
#check APulso.Mesh.edited_uniform
#check APulso.Background.witness
#check APulso.Background.outside_budget
#check APulso.DrivenRows.feedback_error
#check APulso.Nine.test_accuracy
#check APulso.observable_gap_of_wiener
#check APulso.observable_lt_of_planar
#print APulso.Nine.Separation
#check APulso.Nine.pulse_separation
#check APulso.Nine.balanced_separation
#check APulso.Nine.no_reader
#check APulso.Nine.return_identity
#check APulso.Nine.return_limit
#check APulso.Nine.side_limit
#check APulso.Nine.returnPulse_separation
#print APulso.Nine.SignalReturn
#print APulso.Nine.Simultaneous
#check APulso.Nine.simultaneous_return
#check APulso.Nine.no_reader_with_rows
#check APulso.Nine.test_history_iff
#check APulso.Nine.quiet_iff_carrier
#check APulso.Nine.delayed_record_iff
#check APulso.Nine.terminal_state_iff
#check APulso.Arc.backward_of_cost
#check APulso.Feedback.recorded_vs_live
#check APulso.Feedback.Live.tilt_weight_iff
#print APulso.Feedback.Reversal
#check APulso.Feedback.Evolves.merger_requires_silence
#check APulso.Feedback.Reversal.recovers
#check APulso.Feedback.Reversal.switch
#check APulso.Slice.Chain.quiet_iff
#check APulso.Slice.still_example
#check APulso.Slice.uniform_warning
#check APulso.Slice.fixed_wave
#print APulso.Slice.FixedWave
#print APulso.Slice.Moment
#check APulso.Slice.interior_wave
#check APulso.Slice.common_windows
#check APulso.Slice.example_moment
#check APulso.Slice.Current.heat_jet
#check APulso.Slice.Band.sine_limit
#check APulso.Slice.persistent_moment
#check APulso.Slice.FlatPair.after
#check APulso.SlowMode.lamp
#check APulso.SlowMode.joined_lamp
#check APulso.Slice.which_way
#check APulso.SlowMode.turn_count
#check APulso.SlowMode.late_sign_of_zero_amplitude
#check APulso.Slice.Late.one_wind
#check APulso.Slice.Late.reversal
#check APulso.Slice.Exact.Frame.transfer
#check APulso.Slice.Late.identify_exact
#check APulso.Slice.Late.explicit_dates
#check APulso.Slice.Late.too_few
#check APulso.Slice.Late.scale_iff
#check APulso.Slice.Late.identify_mixed
#check APulso.Slice.Late.design_coordinates
#check APulso.Slice.Late.scale_order
#check APulso.Planar.global
#check APulso.Trip.returning_rate
#check APulso.Trip.early_return
#check APulso.Trip.live_vs_recorded
#check APulso.Trip.amplification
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
#print axioms APulso.Arc.response
#print axioms APulso.replays_of_budget
#print axioms APulso.reader_of_budget
#print axioms APulso.forcedSwitchOff_pos_iff
#print axioms APulso.forcedValue_peak
#print axioms APulso.StableTest.edit_bound
#print axioms APulso.Mesh.edited_uniform
#print axioms APulso.Background.witness
#print axioms APulso.Background.outside_budget
#print axioms APulso.Nine.test_accuracy
#print axioms APulso.observable_lt_of_planar
#print axioms APulso.Nine.pulse_separation
#print axioms APulso.Nine.balanced_separation
#print axioms APulso.Nine.no_reader
#print axioms APulso.Nine.return_identity
#print axioms APulso.Nine.return_limit
#print axioms APulso.Nine.side_limit
#print axioms APulso.Nine.returnPulse_separation
#print axioms APulso.Nine.simultaneous_return
#print axioms APulso.Nine.no_reader_with_rows
#print axioms APulso.Nine.test_history_iff
#print axioms APulso.Nine.quiet_iff_carrier
#print axioms APulso.Nine.RowSystem.order_error
#print axioms APulso.Nine.one_clock_iff
#print axioms APulso.Nine.high_orders_positive
#print axioms APulso.Nine.first_difference
#print axioms APulso.Nine.Pulse.miss_finite_tests
#print axioms APulso.Nine.Pulse.independent_orders
#print axioms APulso.Nine.later_record
#print axioms APulso.Nine.finite_coast_exceptions
#print axioms APulso.Nine.terminal_state_iff
#print axioms APulso.Nine.delayed_record_iff
#print axioms APulso.Arc.backward_unique
#print axioms APulso.Arc.collision_cost
#print axioms APulso.Arc.probes_iff
#print axioms APulso.Shear.coast_fading
#print axioms APulso.Feedback.recorded_vs_live
#print axioms APulso.Feedback.live_endpoints
#print axioms APulso.Feedback.Live.unique
#print axioms APulso.Feedback.Live.tilt_iff
#print axioms APulso.Feedback.Live.tilt_weight_iff
#print axioms APulso.Feedback.Evolves.unique
#print axioms APulso.Feedback.Evolves.first_contact_silent
#print axioms APulso.Feedback.Reserve.evolve
#print axioms APulso.Feedback.carry_accuracy
#print axioms APulso.Feedback.carry_symmetry
#print axioms APulso.Feedback.reversal
#print axioms APulso.Feedback.Reversal.recovers
#print axioms APulso.Feedback.Reversal.visible
#print axioms APulso.Feedback.Reversal.switch
#print axioms APulso.Feedback.example_reversal
#print axioms APulso.Slice.still_example
#print axioms APulso.Slice.uniform_warning
#print axioms APulso.Slice.Cluster.entry_limit
#print axioms APulso.Slice.fixed_wave
#print axioms APulso.Slice.interior_wave
#print axioms APulso.Slice.common_windows
#print axioms APulso.Slice.example_moment
#print axioms APulso.Slice.Band.sine_limit
#print axioms APulso.Slice.FlatPair.after
#print axioms APulso.SlowMode.joined_lamp
#print axioms APulso.Slice.which_way
#print axioms APulso.SlowMode.turn_count
#print axioms APulso.SlowMode.late_sign_of_zero_amplitude
#print axioms APulso.Slice.Late.one_wind
#print axioms APulso.Slice.Late.reversal
#print axioms APulso.Slice.Late.identify_exact
#print axioms APulso.Slice.Late.explicit_dates
#print axioms APulso.Slice.Late.too_few
#print axioms APulso.Slice.Late.scale_iff
#print axioms APulso.Slice.Late.identify_mixed
#print axioms APulso.Slice.Late.scale_order
#print axioms APulso.Planar.global
#print axioms APulso.Trip.returning_rate
#print axioms APulso.Trip.early_return
#print axioms APulso.Trip.live_vs_recorded
#print axioms APulso.Trip.amplification
EOF
```

These proofs use only `propext`, `Classical.choice` and `Quot.sound`.
To replay the project declarations in the Lean kernel, run
`lake env leanchecker -v APulso RestoreShear ActionLoop`.

## Next questions

[What sets the constant?](docs/coalescing.md#what-sets-the-constant)
For $m$ dates collapsing to one positive time at spacing $h$, does
the optimal scale divided by $h^{m-1}$ converge?

[Move the switch earlier](docs/moment.md#move-the-switch-earlier).
Can a fixed later signal still escape every finite derivative test
if the flow has already coasted for a prescribed positive time at
the instant of inspection?

Can a nonzero $C^1$ profile that changes sign arbitrarily close to
its onset annihilate [every transfer order](docs/one-clock.md#what-is-still-hidden)?
Start from the [backward kernels and compact moment representation](docs/transfer-kernels.md).
This is the remaining case for identifying a transverse profile
from the terminal sine measurement at accumulating kick amplitudes.
Equivalently, does agreement at the switch predict
[agreement after coasting](docs/coast-record.md#the-remaining-single-clock-problem)?

[How early do the shears cross?](docs/reversal.md#how-early-does-the-crossing-occur)
A logarithmic factor appears in the numerical experiment. Can the direct
heat response at the original merger date predict its coefficient?

How much can a short burst change the velocity for a given amount of
concentrated action? Start with the [low Fourier row](docs/phase.md#the-surviving-mode)
and the [bound on nonlinear transfer](docs/switch-off.md#next-question).
