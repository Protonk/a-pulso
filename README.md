# A pulso

Does a forced three-dimensional Navier–Stokes flow on the torus reach
the chosen time? If it does, can it continue forever with the force
switched off there?

[Read the paper](paper/A-PULSO.pdf) · [Subject index](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=subject-index) · [Start from Clay's statement](index/clay.md) · [Play Freeboard](https://protonk.github.io/a-pulso/freeboard/)

For smooth data and projected forcing, [§1.28.3](docs/smooth.md) identifies
arrival with a smooth periodic velocity and pressure through both ends of
the interval. At arrival [Toromi](https://github.com/Protonk/toromi/tree/21497d2c5f175259ac7baea1776362e619e45592)
assigns the velocity a number $G$. It is positive exactly when the
unforced strong solution lasts forever. We have criteria for these
two outcomes. [Test a proposed periodic breakdown](docs/periodic.md)
against the first one and see what it would force the Fourier modes to do.

[Current abstract](paper/A-PULSO.md) · [BRASS-RING.md](paper/BRASS-RING.md), the abstract we want to earn

## Where to start

Run one check from the repository root. Each guide gives the tools and
the longer checks for that area.

| Question | Guide | First check |
| --- | --- | --- |
| Which statements support a passage? | [Proof and Lean library](paper/README.md) | `python3 -B paper/addresses.py --lean 1.28.3` |
| Can I find the same step by subject? | [Index](index/) · [Rocq footnotes](connections/) | `python3 -B index/catalogue.py --trace Smoothness` |
| Can two dry strokes spill together? | [Freeboard](examples/freeboard/) · [Water equations](examples/Water/) | `node examples/freeboard/check.mjs` |
| What if I remove one push? | [Headless Waterworks](waterworks/) · [Performance records](waterworks/performance/) | `node --test waterworks/impulse_test.js` |

Use `lake build` to check the [Lean library](APulso.lean). The
[statement guide](paper/Check.lean) follows the [manuscript](paper/A-PULSO.md).
For §1.42 [deal the fourteenth card](https://protonk.github.io/a-pulso/ace/)
or try the [exercises](paper/onboarding/ace.md).

**Publishing.** On `main`, [Pages](.github/workflows/pages.yml) publishes
the [site](site/) and the checked-in PDF together when either changes.
Rebuild the PDF after editing the manuscript. A paper-only release runs
the card and pool checks. Changes to the pool or Waterworks also run
the numerical and film comparisons. A change confined to the lab
leaves the public site alone.

**Earlier experiments.** [Open the lab edition](paper/README.md#older-calculations)
for the console toys, sealed strip, interactive Impulse film and older
calculations. The current pool and headless trials share the same solver.
