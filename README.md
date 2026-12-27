# A pulso

A pulso is a paper and a Lean proof library about the forced three-dimensional Navier–Stokes equation on the periodic torus. At any instant during a forced motion, what would happen if we turned the force off? If we changed one earlier push, how much of the history would we need to answer the question again?

[Read the paper (PDF)](paper/A-PULSO.pdf) · [Two threads](https://protonk.github.io/a-pulso/) · [Freeboard](https://protonk.github.io/a-pulso/freeboard/) · [Lean library](APulso/)

## The paper

*A pulso: What if we turned the force off?* first asks whether the forced motion reaches the chosen time. If it does, the velocity there starts a new, unforced motion. [Toromi](https://github.com/Protonk/toromi/tree/21497d2c5f175259ac7baea1776362e619e45592) assigns that velocity a number $G$ between zero and one. It is positive exactly when the unforced strong solution lasts forever.

We give conditions for reaching the chosen time and bounds on how much an earlier push can change $G$. It also asks what a velocity history can tell us about the particles. Two flows can have identical velocities from switch-off onward and leave a marked particle at different heights. [Editable manuscript](paper/A-PULSO.md) · [Guide to the proof](paper/README.md)

## Play

Two ways to use a [calculation from Lean](examples/Water/README.md) in a browser.

[**Two threads**](https://protonk.github.io/a-pulso/) draws the paths of particles. One line makes the same excursion in two flows. Halfway through, both fluids come to rest while the forces are still acting. What happens if we give both the same sideways push?

[**Freeboard**](https://protonk.github.io/a-pulso/freeboard/) uses a short unforced motion at each step of a [pool simulation](examples/freeboard/README.md). The water near the bottom can move differently from the water at the surface. Can two strokes spill water if neither would do it alone?

## The library

The Lean package builds on Toromi’s unforced flow. Use `import APulso` to work with prescribed forces, changes to earlier kicks and the unforced motion after release. To inspect a result, find its section number in [the formal statements](paper/Check.lean) and follow the theorem name to its proof.

With Git and Elan installed, run these commands from the repository root to build the library and print the statements in paper order.

```sh
lake build
lake build Toromi.LifetimeLatticeBound
lake env lean -DwarningAsError=true paper/Check.lean
```

[Public imports](APulso.lean) · [Source modules](APulso/) · [Verification guide](paper/README.md#read-the-formal-statements)
