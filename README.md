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

## See it happen

Run this from the repository root with Python 3.6 or later. It uses only
the standard library.

```sh
python3 -B examples/shear.py
```

A heat shear coasts for $1/8$ of a time unit. One kick restores its initial
velocity exactly, yet $Q$ falls from $0.60653066$ to $0.54302517$.
The script checks this loss, then repeats the experiment with finer kicks.
[The calculation](examples/README.md) explains how the limiting force holds
the velocity still while the discount keeps falling.

## Check the proofs

With Git and [Elan](https://github.com/leanprover/elan) installed, run
these commands from the root. The first fetches dependencies and the
Mathlib cache. The second compiles the required Toromi modules, the
library and the shear example. Subsequent builds need only `lake build`.

```sh
lake update
LEAN_NUM_THREADS=2 lake build
```

The project pins Lean 4.33.1 and Toromi's [Lean package at `21497d2`](https://github.com/Protonk/toromi/tree/21497d2c5f175259ac7baea1776362e619e45592/formal).
Lake uses its own checkout under `.lake/`. No sibling repository is required.
Use `import APulso` for the library and `import RestoreShear` for the example.
The names below are in the `APulso` namespace.

| Start here | What Lean checks |
| --- | --- |
| [Pulse.lean](APulso/Pulse.lean) | `History.balance` sums signed jumps. `History.variation_le_cost` bounds their total variation. |
| [Budget.lean](APulso/Budget.lean) | `History.switchOff` bounds the unforced tail. `ForcedOn.increment` and `ForcedOn.switchOff` work along a supplied regular path. |
| [RestoreShear.lean](examples/RestoreShear.lean) | `Example.restore` and `Example.stationary` check one restoration and the limiting forced equation. |

To see the first result with its hypotheses and axioms, run

```sh
lake env lean --stdin <<'EOF'
import APulso
#check APulso.History.balance
#check APulso.History.switchOff
#print axioms APulso.History.switchOff
EOF
```

The proof uses only `propext`, `Classical.choice` and `Quot.sound`.
To replay the project declarations in the Lean kernel, run
`lake env leanchecker -v APulso RestoreShear`.

## Next question

Can we construct a forced path by replacing a smooth force on each short
interval with a kick at its end? To pass to the nonlinear equation we
need control of the velocities as the mesh shrinks. The [research
note](docs/switch-off.md#constructing-the-forced-path) gives a
stability estimate to try and the Toromi lemmas to start from.
