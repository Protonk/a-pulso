# A pulso

A pulso is a paper and a Lean proof library about the forced three-dimensional Navier–Stokes equation on the periodic torus. At any instant during a forced motion, what would happen if we turned the force off? If we changed one earlier push, how much of the history would we need to answer the question again?

[Read the paper (PDF)](paper/A-PULSO.pdf) · [Two threads](https://protonk.github.io/a-pulso/) · [Freeboard](https://protonk.github.io/a-pulso/freeboard/) · [Lean library](APulso/)

## The paper

*A pulso: What if we turned the force off?* first asks whether the forced motion reaches the chosen time. If it does, the velocity there starts a new, unforced motion. [Toromi](https://github.com/Protonk/toromi/tree/21497d2c5f175259ac7baea1776362e619e45592) assigns that velocity a number $G$ between zero and one. It is positive exactly when the unforced strong solution lasts forever.

The paper gives conditions for reaching the chosen time and bounds on how much an earlier push can change $G$. It also asks what a velocity history can tell us about the particles. Two flows can have identical velocities from switch-off onward and leave a marked particle at different heights. [Editable manuscript](paper/A-PULSO.md) · [Guide to the proof](paper/README.md)

## Two threads

One line of particles makes the same excursion in two flows. Halfway through, both fluids come to rest while the forces are still acting. Give both fluids the same sideways push. From above the threads still coincide. Look from the side at switch-off, then try cutting both drives at the push. [Watch Two threads](https://protonk.github.io/a-pulso/)

## Freeboard

Push the water toward a wall of the pool. As the wave comes back, push with it. Either stroke alone can leave the deck dry. Time the second stroke to catch the returning crest and water spills over the edge. Freeboard runs a separate free-surface model in the browser. [Play Freeboard](https://protonk.github.io/a-pulso/freeboard/) · [How the pool works](examples/freeboard/README.md)

## The library

The Lean package builds on Toromi’s unforced flow. Use `import APulso` to work with prescribed forces, changes to earlier kicks and the unforced motion after release. To inspect a result, find its section number in [the formal statements](paper/Check.lean) and follow the theorem name to its proof.

With Git and Elan installed, run these commands from the repository root to build the library and print the statements in paper order.

```sh
lake build
lake build Toromi.LifetimeLatticeBound
lake env lean -DwarningAsError=true paper/Check.lean
```

[Public imports](APulso.lean) · [Source modules](APulso/) · [Verification guide](paper/README.md#read-the-formal-statements)
