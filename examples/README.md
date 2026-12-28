# Holding a shear still

Run `python3 -B examples/shear.py` from the project root. It uses the standard
library and checks identities in floating point to $10^{-12}$ absolute or
relative tolerance. The printed decimals are illustrative.

Take $b_a=(0,a\cos x,0)$ on Toromi's torus. Advection vanishes and
$\Delta b_a=-b_a$. The two signed Fourier rows have length-one frequencies
and amplitude $|a|/2$ each, so $W_0(b_a)=W_{-1}(b_a)=|a|$.
With the force off, $a(t)=ae^{-t}$ and $G(b_a)=e^{-a^2/2}$.
Toromi's `Lifetime.Certificate.shear_segment` and `shear_observable`
give these scalar restart and switch-off formulas.

Start at $b_1$. Divide $H=1/8$ into $n$ coasts of length $h=H/n$.
After **each** coast, including the last, add $b_\delta$ with
$\delta=1-e^{-h}$ to restore $b_1$. Each coast adds action
$J=(1-e^{-2h})/2$. The accumulated weight at kick $j$ is $p_j=e^{-jJ}$.

Just before and after the kick, the discounted switch-off value $Q=pG$ is

$$
Q_j^-=p_j G(b_{e^{-h}})=p_{j-1} G(b_1),\qquad
Q_j^+=p_j G(b_1).
$$

Every restoration lowers $Q$. A reversed kick would raise it for the
same price. Here all changes have one sign, so

$$
\operatorname{Var}(Q)=Q(0)-Q(H)=(1-p_n)e^{-1/2}
\le C=3\delta\sum_{j=1}^n p_j
=3\delta\,\frac{1-p_n}{e^J-1}.
$$

Already at $n=1$ we return to the initial state but lose $0.06350549$
in $Q$. A free join would miss this entire loss. The short horizon keeps
the bound informative at every mesh size, since
$C\le 3n\delta\le 3H=3/8 < G(b_1)$.
Switch off after the last restoration. The remaining unforced action is
$\int_0^\infty e^{-2t}\,dt=1/2$. The script checks the resulting
[action bound](../APulso/Budget.lean) $nJ+1/2\le -\log(G(b_1)-C)$.

As $h\to0$, both $\delta/h$ and $J/h$ tend to one. A cell integral of
the unit force would give a kick of amplitude $h$. The restoration
differs by $h-\delta=\int_0^h(1-e^{-s})\,ds\le h^2/2$.
The amplitude stays
between $e^{-h}$ and one, hence converges uniformly to one. The limiting
path $b_1$ solves the forced equation exactly with constant force $b_1$.
For this restoration scheme the price tends to $3(1-e^{-H})$, the
discounted residual price $3\int_0^H e^{-t}W_{-1}(b_1)\,dt$.
[Inserting two opposite kicks](../docs/dipole.md) preserves the weak
force limit and changes both the limiting price and $Q$.
Maintain the constant force $b_1$ forever and
$p(t)=e^{-t}\to0$ even though the solution is stationary and every
switch-off has $G=e^{-1/2}$.

[RestoreShear.lean](RestoreShear.lean) checks two parts of the calculation.
`APulso.Example.restore` uses the scalar heat identity and the kick estimate
to prove $0<Q_1^{-}-Q_1^{+}\le 3p_1\delta$ for any $h>0$.
`APulso.Example.stationary` verifies the limiting equation and unit price
rate at the level of signed Fourier rows. The mesh limit above is an
analytic calculation for this shear.

## A prescribed jump under the same force

Run `python3 -B examples/forced_replay.py`. The unit force now
delivers its actual cell integral, a kick of amplitude $h$ at the end
of each cell of length $h$. An extra increment $z=-1/24$ arrives at
$\tau=1/24$ while the force keeps acting until $H=1/8$.

The continuous amplitude after the jump is $1+ze^{-(t-\tau)}$.
[Example.edited_shear_tendsto](RestoreShear.lean) checks convergence
to the corresponding fresh $G$ for any vanishing mesh. The
[calculation](../docs/continuous.md#try-it) compares field, action
and reading errors on grids whose nodes all miss $\tau$.

## Identical translation readings, opposite changes

Run `python3 -B examples/brocot.py`. Two unforced periodic velocities
agree at every initial refinement depth. Their first refinement starts
by growing in one and shrinking in the other. The [calculation](../docs/brocot.md)
also varies how many interactions it takes for a hidden sign to change
the power of a single Fourier mode.

## How much can one marked effect recover?

Run `python3 -B examples/contact.py`. It builds the matrix of §1.19.15
and repeats the experiment with more vertical launch rows in the same
cosine wind. At width $m$ the initial rows have $|j|\le m$. The recurrence
includes the rows reached after launch.

Write $r_j=(-i)^{|j|}c_j$ and take $r_0$, the $m$ sums $r_{-j}+r_j$
and the $m$ left entries $r_{-j}$ as launch coordinates. The central
row only sees the first $m+1$ coordinates. In derivatives of the effect
$[r_0,e^{-t}r_{-1}]$, each real product therefore includes at least
one of these. Count each unordered pair once, including squares.
This gives $(m+1)(3m+2)/2$ columns.

Use that many consecutive derivatives starting at order zero. The
script checks for a pivot in every column and solves for a combination
giving the squared magnitude of the initial centre plus the squared
magnitudes of all the reflected sums. Each printed sign is the sign
of one weight, in order of differentiation.

[The three-row calculation](../APulso/ThreeRows.lean) is proved in
the library. For widths 2 through 5 these are experiments with rational
numbers. In particular at width 4 the weights are all negative. Can the
matrix lose rank at a larger width?

At width four, [nine rows](nine_rows.md) asks which of the remaining
ambiguities can be supplied by two launches. Run `python3 -B examples/nine_rows.py`
for the two matrix tests and `python3 -B examples/restore_products.py`
to reconstruct a table with five readings withheld.

At width five, [eleven rows](eleven_rows.md) asks whether the initial
centre could have been empty. Compare `python3 -B examples/empty_centre.py 5`
with `python3 -B examples/vanishing_minors.py` (NumPy).
The first finds an ambiguity after 37 readings. The second eliminates
all ambiguity about the products after 38. Omit the width argument in
the first command to run through width eight.

How many different tables could share **one** such record?
Run `python3 -B examples/three_at_31.py --empty` and repeat without
`--empty`. [One record](one_record.md) explains why the two occupied
alternatives in the first experiment part in opposite directions
from the same empty centre.

[One velocity increment for everyone](one_record.md#one-velocity-increment-for-everyone)
compares keeping each label's record with requiring all six launches
to share a single record. Run `python3 -B examples/common_kick.py`.

[Does the new wave have to carry the news?](relay.md) follows a comparison
through three derivatives, then interrupts one horizontal wave in two ways.
Run `python3 -B examples/relay.py`.
With both transports restored, [follow the two changes](relay.md#does-the-comparison-turn-while-the-wave-is-growing)
as they exchange order, then [follow the wave past its peak](relay.md#follow-the-wave-past-its-peak).
Run `python3 -B examples/relay_turn.py` (NumPy).
