# From the Clay problem to the subject index

The numbers in parentheses follow the main text of [Charles Fefferman’s
problem statement](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf).
Look up the headings in bold in the printed index, choose the distinction
underneath and follow its link. A section number refers to *A pulso*.

## Which question?

All four alternatives use three space dimensions, positive viscosity
and smooth divergence-free initial velocity. None is settled here.

| Statement | Domain | Question |
| --- | --- | --- |
| A, B | A on the whole space, B periodic | Does every admissible initial velocity admit a global smooth solution with zero force? |
| C, D | C on the whole space, D periodic | Can one choose admissible data and force for which no global solution meets the requirements? |

Zero force is allowed in C and D. For D, an obstruction must exclude
every admissible solution for the chosen data.

## Which conditions?

| Clay | Where to look in *A pulso* |
| --- | --- |
| (1)–(3) momentum, divergence and starting velocity | **Navier–Stokes equation**, **Incompressibility**, **Initial data**, **Viscosity**. [§1.1.1](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-state) uses viscosity one, period $2\pi$ and mean-zero $H^5$ states. Each nonzero Fourier coefficient is perpendicular to its key. The equation uses projected force. |
| (4)–(7) whole space | Rapid spatial decay of the initial data, rapid decay of the force in space and time, including derivatives, smooth fields and uniformly bounded energy. **Energy** in [§1.25.1](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-allowance-on-every-attained-interval) controls a normalized periodic integral on attained intervals. Repeating a nonzero periodic field over all space gives infinite energy. |
| (8)–(9) periodic data | **Periodicity**, **Force**. Clay uses smooth unit-periodic data with rapid time decay of the force and all its derivatives. [§1.3.1](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-prescribe-force-and-choose-edit) prescribes a projected force continuous in $H^5$ through a fixed horizon. |
| (10)–(11) periodic solution | **Pressure**, **Smoothness**. Read velocity periodicity together with the Errata on pressure below. Both fields must be jointly smooth in space and time through the initial date, on the entire half-line. |

## Smooth in which variables?

For an initial velocity, **Smoothness** concerns space. At one
Fourier row it can concern time alone. For (11) it includes all mixed
derivatives of **both** fields. The pressure may be normalized to have
zero spatial mean at each time.

The distinction matters even for an unforced **Shear**. In
[§1.28.3](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-which-derivatives-belong-to-coast)
the motion lasts forever, every row is entire in time, and the third
time derivative of the velocity becomes unbounded towards launch.
The datum belongs to $H^5$ and fails the smooth-data premise.
Restarting at a positive time removes the defect.

Conversely, with smooth data and jointly smooth projected forcing,
§1.28.3 proves joint regularity on each **attained** closed interval.
[Lean checks both directions](../APulso/SmoothArrival.lean) in the
mean-zero state representation. Under **Attainment** look for
*existence of the periodic pair on a closed interval*.
[Changing units and restoring the mean and pressure](../docs/smooth.md)
gives the correspondence with the periodic equations. This leaves
the question of reaching every finite horizon. For D the force also
has to meet (9). Even a smooth force with exponentially decaying
amplitude can have a first time derivative that repeatedly reaches one.

## Which pressure?

The [Errata appended to the statement](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf)
explicitly add pressure periodicity under (8). With
periodic pressure, averaging (1) over a cell gives $m'=h$ for mean
velocity $m$ and mean force $h$. The gradient and Laplacian average to
zero, as does convection by (2).

Under **Pressure** compare *periodic gradient removed by projection*
with *affine part on the cover for the mean balance*.
Given a global arc in the accelerating frame,
[§1.12.9](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-return-to-laboratory)
allows $(h-2\lambda e)\cdot x$ to produce $m'=2\lambda e$. This part
is periodic only when $h=2\lambda e$. With zero mean force, periodic
pressure keeps the mean velocity constant. The **Discount** there
measures only the fluctuation.

## Which failure?

Under **Global existence**, [§1.1.2](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-fresh-clock)
identifies $G(a)>0$ with infinite unforced lifetime from $a$.
Under **Attainment**, the constant-one test detects arrival.
Under **Switch-off**, positivity of the $G$ test also requires a
global unforced future ([§1.3.18](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-attainment)).
Under **Blowup time**, [§1.39.1](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-find-first-missing-date)
assumes a missed horizon to locate the first missing date. That
conditional argument supplies no example for D.
