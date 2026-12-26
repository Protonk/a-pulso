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
The [mesh argument](docs/cells.md) treats cell integrals of one fixed
continuous force in $H^5$ under a strict budget. A separate
[stability estimate](docs/stability.md) compares cumulative impulses.
Both arguments are on paper.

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
all eight answer patterns on three loops. The [new account](docs/causal-archaeology.md)
links each result to its Lean proof.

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
| [RestoreShear.lean](examples/RestoreShear.lean) | `Example.restore` and `Example.stationary` check one restoration and the limiting forced equation. |
| [Response.lean](APulso/Response.lean) and [Observation.lean](APulso/Observation.lean) | `History.future_eq_iff` characterizes future agreement. `History.recover_iff` gives the criterion for recovering earlier facts. |
| [Shear.lean](APulso/Shear.lean) and [ShearHistory.lean](APulso/ShearHistory.lean) | `Shear.wave_flow` identifies the full unforced field. `Shear.execute` realizes a whole schedule. |
| [ActionLoop.lean](examples/ActionLoop.lean) | `Example.loop` and `Example.short_loop` check the three-kick histories. |
| [Repair.lean](APulso/Repair.lean) | `DoubleLoop.recover_iff` and `estimate_iff` give the exact and approximate answers possible after withholding a kick. |
| [Menu.lean](APulso/Menu.lean) | `Loops.menu_iff` gives the exact number of bits. `Loops.short_comparisons` puts the obstruction inside arbitrary time and action ceilings. |

To inspect the statements and axioms, run

```sh
lake env lean --stdin <<'EOF'
import ActionLoop
#check APulso.History.balance
#check APulso.History.switchOff
#check APulso.Example.short_loop
#check APulso.History.recover_iff
#check APulso.Loops.menu_iff
#check APulso.Loops.short_comparisons
#print axioms APulso.History.switchOff
#print axioms APulso.Example.short_loop
#print axioms APulso.Loops.short_comparisons
EOF
```

These proofs use only `propext`, `Classical.choice` and `Quot.sound`.
To replay the project declarations in the Lean kernel, run
`lake env leanchecker -v APulso RestoreShear ActionLoop`.

## Next questions

What changes when the retrospective answer only needs to meet a
[fixed tolerance](docs/causal-archaeology.md#the-next-question)?
The sign experiments distinguish effects whose sizes tend to zero.

How much can a short burst change the velocity for a given amount of
concentrated action? Start with the [low Fourier row](docs/phase.md#the-surviving-mode)
and the [bound on nonlinear transfer](docs/switch-off.md#next-question).
