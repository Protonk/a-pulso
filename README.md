# A pulso

A pulso is a paper and a Lean proof library about the forced three-dimensional Navier–Stokes equation on the periodic torus. At any instant during a forced motion, what would happen if we turned the force off? If we changed one earlier push, how much of the history would we need to answer the question again?

[Read the paper (PDF)](paper/A-PULSO.pdf) · [Subject index](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=subject-index) · [A pulso](https://protonk.github.io/a-pulso/) · [Freeboard](https://protonk.github.io/a-pulso/freeboard/) · [Lean library](APulso/)

## The paper

*A pulso: What if we turned the force off?* first asks whether the forced motion reaches the chosen time. If it does, the velocity there starts a new, unforced motion. [Toromi](https://github.com/Protonk/toromi/tree/21497d2c5f175259ac7baea1776362e619e45592) assigns that velocity a number $G$ between zero and one. It is positive exactly when the unforced strong solution lasts forever.

We give conditions for reaching the chosen time and bounds on how much an earlier push can change $G$. Two flows can have identical velocities from switch-off onward and leave a marked particle at different heights. In §1.12 we recover $G$ from [forced runs alone](docs/acceleration.md) by varying a spatially uniform acceleration. [Editable manuscript](paper/A-PULSO.md) · [Guide to the proof](paper/README.md)

[Look up a term](index/) or [start from the Clay problem](index/clay.md). The frame calculation permits an affine pressure on the cover. The corrected periodic problem fixes mean acceleration through the applied force. [When does an arc give a smooth periodic solution?](docs/smooth.md) follows both velocity and pressure through the initial date.

In §1.42 [deal the fourteenth card](https://protonk.github.io/a-pulso/ace/). Walk a missing rank from four to jack and decide where to move the ace. Then ask which Fourier rows have to change roles together. [Four exercises](paper/onboarding/ace.md) lead into the argument. [Three dates for the same rows](docs/three-dates.md) asks how long the agreement could last under two additional hypotheses.

Follow the [footnotes](connections/) from two proposed traces on [§1.39.3](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-trace-tests) to the price of using the same answer for both. The notes lead back to the paper and to short proofs in Rocq.

## Freeboard

Can two strokes spill water if neither would do it alone? [Try it in the pool](https://protonk.github.io/a-pulso/freeboard/). The [simulation](examples/freeboard/README.md) uses a short [unforced motion](examples/Water/README.md) to update the currents near the surface and the bottom.

The [JavaScript toys](examples/freeboard/toys.md) let you repeat a stroke at a different time, read the current at one place or release a hoop into the moving water.

[Play Impulse](https://protonk.github.io/a-pulso/waterworks/). Remove one push from the film. Can the same edit save water now and spill more later?

In [Waterworks](waterworks/), lift the hand and remove the hoop, then find the dividing rim height with a bell. [Use contrast dye](waterworks/README.md#follow-a-drop) to ask which water went over. The [plan](WATERWORKS-PLAN.md) and [experiment notebook](FREEBOARD-PLAN.md) describe the three tanks and the tests behind them.

The [maintenance proposal](docs/retirement.md) lists which experiments we could retire and how to reproduce them from an earlier edition. All current players are still available.

## The library

The Lean package builds on Toromi’s unforced flow. Use `import APulso` to work with prescribed forces, changes to earlier kicks and the unforced motion after release. To inspect a result, find its section number in [the formal statements](paper/Check.lean) and follow the theorem name to its proof.

For the pool, use `import Freeboard`. The [red bead example](examples/Water/README.md#start-from-the-red-bead) starts from two saved velocities and a time in seconds. For the proof, the [library guide](paper/README.md#use-the-library) connects the endpoint test, global continuation and replay. [`SquareSafety.uniform`](APulso/SquareSafety.lean) gives one Fourier radius throughout a global coast under a common third moment bound. On a missed horizon [`SquareWindow.application`](APulso/SquareWindow.lean) bounds the rates and prices a successful restart from matching rows. General global regularity remains open in this draft.

With Git and Elan installed, run these commands from the repository root to build the library and print the statements in paper order.

```sh
lake build
lake build Toromi.LifetimeLatticeBound
lake env lean -DwarningAsError=true paper/Check.lean
```

[Public imports](APulso.lean) · [Source modules](APulso/) · [Verification guide](paper/README.md#read-the-formal-statements)
