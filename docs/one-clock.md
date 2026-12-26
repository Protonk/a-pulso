# One clock and many kicks

Fix the transverse background $a(t)e_z\cos x$, the kick time $s$,
and the horizon $H>s$. Apply $\varepsilon e_x\cos y$ and let the
original force continue. For each sufficiently small nonzero amplitude,
read only the signed test $T_a(H;\varepsilon)$ against $\sin x\cos y$.
Use a fresh run of **the same profile** each time. Can this family
determine $a$ on $[s,H]$?

[Signal return](signal-return.md) gives a different profile in the
kernel for each fixed small kick. At a single amplitude the whole
trace determines the profile. Neither result decides the question here.
The observable is the signed row test at an attained endpoint. This
experiment does not measure the switch-off lifetime $G$.

## What the pulse experiment uses

[Sontag, Wang and Megretski, *Input Classes for Identifiability of
Bilinear Systems*](https://sontaglab.org/FTPDIR/sontag_wang_megretski_inputs_tac_54_195_207.pdf)
(IEEE TAC 54, 195–207, 2009, Theorems 3 and 4 and ``V–VI)
treat a finite-dimensional unknown system, with output $cx$.
In type I, $\dot x=(A+uN)x+bu$ starts at zero. In type II,
$\dot x=(A+uN)x$ starts at $b$. At fixed nonzero pulse height
$\alpha$, write $B=A+\alpha N$. The proof uses two independent
variables, width $\tau$ and delay $r$ after switch-off. The experiment
gives

$$
ce^{Ar}x(\tau),\qquad
x_I(\tau)=\alpha\int_0^\tau e^{Bv}b\,dv,\qquad
x_{II}(\tau)=e^{B\tau}b.
$$

For fixed dimension, on the paper's generic classes, equality of
the pulse records gives full input/output equivalence. The following
steps explain what the two variables buy.

1. The triple $(A,b,c)$ is minimal. For a common good width the
   switched state is cyclic for $A$ in each system. Indeed the state
   tends to $b$ at small widths, after dividing by $\alpha\tau$ in
   type I. The controllability determinant stays nonzero.
2. Varying $r$ at that width gives a minimal linear realization up to
   a single change of basis. In those coordinates $A,c$ agree.
   Observability along the tail now identifies the **vector** $x(\tau)$
   for every width in those same coordinates.
3. Differentiate in width once and divide by $\alpha$ for type I.
   Both cases now give $e^{B\tau}b$. Successive derivatives yield
   $B^k b$. Controllability of $(B,b)$ makes these vectors span,
   determining $B$, hence $N$. The paper also discusses finite
   experimental designs in `III.A. The continuum is a convenient
   route to the proof.

The sampling counterexample in `VI puts the widths and sample times
on a grid of spacing $\Delta$. In real coordinates for a conjugate
eigenvalue pair write $B=pI+\omega J$ with $J^2=-I$.
Take $B'=B+(2\pi\ell/\Delta)J$ with a different frequency magnitude,
keep $A,c$, and set $N'=(B'-A)/\alpha$, $b'=B'B^{-1}b$ in type I.
The step exponentials agree. So do the integrated input terms since
$B'^{-1}b'=B^{-1}b$. This hides the frequency shift at every on-grid
step and leaves even the continuous off-tail identical for grid widths.
The intervening on-dynamics differ. The grid supplies no widths
accumulating at a finite point.

With one height parameter, a derivative typically combines many ordered
interactions. For example the coefficient of $\beta^j$ in
$c(A+\beta N)^k b$ sums all words with $j$ occurrences of $N$.
The paper's constant-input counterexamples caution against treating
those words as separately observed. In our problem the coupling and
heat rates are known. The unknown is a time function. There is no
tail providing a full state, and no finite controllability matrix.
The useful transfer is to extract exactly what a varying real
parameter supplies, then test that family for completeness.

[The first-room experiment](first-room.md) gives a geometric warning.
The derivative at a suitable visit recovers one bit. Even arbitrary
changes to the first room at the terminal visit cannot get past
the common convex hull. There the loss comes from an exact
factorization, independent of sampling density.
