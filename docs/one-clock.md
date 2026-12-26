# One clock and many kicks

Fix the transverse background $a(t)e_z\cos x$, the kick time $s$,
and the horizon $H>s$. Apply $\varepsilon e_x\cos y$ and let the
original force continue. For each sufficiently small nonzero amplitude,
read only the signed test $T_a(H;\varepsilon)$ against $\sin x\cos y$.
Use a fresh run of **the same profile** each time. Can this family
determine $a$ on $[s,H]$?

[Signal return](signal-return.md) gives a different profile in the
kernel for each fixed small kick. At a single small nonzero amplitude the whole
trace determines the profile. Neither result decides the question here.
The observable is the signed row test at an attained endpoint. This
experiment does not measure the switch-off lifetime $G$.

**Answer so far.** Each odd power of kick amplitude supplies a new
linear measurement. [Every finite menu](#every-finite-menu-can-miss)
in a common small range can be silent on a nonzero profile. [An accumulating set of kicks](#a-head-start-is-enough)
separates any pair whose difference begins on one side of zero.
The [remaining question](#what-is-still-hidden) concerns differences
which take both signs arbitrarily close to their onset.

## What the pulse experiment uses

[Sontag, Wang and Megretski, *Input Classes for Identifiability of
Bilinear Systems*](https://sontaglab.org/FTPDIR/sontag_wang_megretski_inputs_tac_54_195_207.pdf)
(IEEE TAC 54, 195–207, 2009, Theorems 3 and 4, Sections V–VI)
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
   experimental designs in Section III.A. The continuum is a convenient
   route to the proof.

The sampling counterexample in Section VI puts the widths and sample times
on a grid of spacing $\Delta$. In real coordinates for a conjugate
eigenvalue pair write $B=pI+\omega J$ with $J^2=-I$.
For an integer $\ell$ take $B'=B+(2\pi\ell/\Delta)J$ with a different nonzero frequency magnitude,
keep $A,c$, and set $N'=(B'-A)/\alpha$, $b'=B'B^{-1}b$ in type I.
The step exponentials agree. So do the integrated input terms
$\alpha(e^{B\Delta}-I)B^{-1}b$ since $B'^{-1}b'=B^{-1}b$. This hides the frequency shift at every on-grid
step and leaves even the continuous off-tail identical for grid widths.
The intervening outputs during the pulse differ for the observable
oscillations in the example. The grid supplies no widths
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

## A complete description of the measurements

Write $p(t)=e^{-(t-s)}$, $r_m=1+m^2$ and

$$
R_m f(t)=\int_s^t e^{-r_m(t-x)} f(x)\,dx.
$$

All coefficients below are real linear functionals of the profile.
With $m\in\mathbb Z$ set

$$
L^a_{0,m}=\mathbf1_{|m|=1} R_m(pa/4),\qquad
L^a_{k+1,m}=R_m\left(p\,\frac{L^a_{k,m-1}+L^a_{k,m+1}}{2}\right).
$$

Every order requires only finitely many rows. After $k$ steps a
contributing row has $|m|\le k+1$ and $m+k$ odd. In particular
the experiment gives

$$
T_a(H;\varepsilon)
=\varepsilon\sum_{j\ge0}(-1)^j\varepsilon^{2j}L^a_{2j,1}(H).
$$

Here and below we use actual replays for sufficiently small kicks.
For a continuously differentiable profile the baseline force has
amplitude $a'+a$. The existence theorem `Nine.small_transverse`
supplies the replays, and `Nine.change_system` gives their row equations.

**Error control.** Write $z_m$ for the vertical Fourier change at
$(1,m,0)$ divided by $\varepsilon$. Its direct source is
$-i\,pa/4$ at $m=\pm1$. Its feedback is $-i\varepsilon$ times
the weighted neighbor average in the recursion. For
$\gamma=|\varepsilon|(H-s)<1$ the expansion through order $n$
satisfies, simultaneously in $m$ and $s\le t\le H$,

$$
\left|z_m(t)-\sum_{k=0}^n (-i)^{k+1}\varepsilon^k L^a_{k,m}(t)\right|
\le \gamma^n\frac{\gamma}{1-\gamma}\int_s^H |p(x)a(x)/4|\,dx.
$$

The order-zero bound comes from the bounded row system. Each subsequent
error has zero initial value and is driven by the previous error
through a transfer of norm at most $\gamma$. This proves convergence
without a cutoff on Fourier modes. The measured row obeys
$z_1(H)=-iT_a(H;\varepsilon)/\varepsilon$ by the reflection and phase
symmetries proved in [RowSilence](../APulso/RowSilence.lean).

**Identification criterion.** Two fixed profiles give the same readings
along some nonzero amplitudes accumulating at zero if and only if

$$
L^{a-b}_{2j,1}(H)=0\qquad\text{for every }j\ge0.
$$

In that case they agree for every common replay with $\gamma<1$.
Indeed, subtract the row equations. After the lower orders vanish,
divide the bound by $|\varepsilon|^n$ and let the amplitudes approach
zero. The surviving coefficient must vanish too. The reverse
implication follows by sending $n$ to infinity at fixed kick.
One sign of amplitude suffices. The opposite sign gives the negative
test. This is exact information, with no assertion of stable numerical
differentiation.

See `Nine.order_parity` and `Nine.RowSystem.order_error` in
[KickOrders](../APulso/KickOrders.lean), and `Nine.orders_of_zeros`,
`Nine.RowSystem.zero_of_orders` and `Nine.one_clock_iff` in
[OneClock](../APulso/OneClock.lean).

## A head start is enough

**Theorem.** Suppose $s<d\le H$, $a\ge b$ on $[s,d]$, and
$a(x)>b(x)$ at some $s\le x<d$. Then

$$
L^{a-b}_{2j,1}(H)>0\quad\text{for all sufficiently large }j.
$$

Consequently **every sufficiently small nonzero kick** separates
these two profiles at the one terminal clock. The threshold depends
on the pair. Exchange the profiles for the opposite sign. They may
coincide on an initial interval, separate to infinite order of flatness,
and cross arbitrarily often after $d$. The conclusion concerns
non-equality of the readings. Their actual ordering for tiny kicks
is governed by the *first* nonzero coefficient and its phase.

In particular the family identifies real analytic profiles and profiles
piecewise analytic on a finite partition with analytic extensions through
the ends of the pieces. On the first piece where the difference is
nonzero, its first nonzero Taylor term fixes the sign for a short time.
For a general pair the condition concerns their **difference**. Separate
positivity or monotonicity of the two profiles would not imply it.

### Proof

Write $f=(a-b)_+$ and $g=(b-a)_+$. Choose $x<B<d$. The early
source $f$ has already been positive by $B$, while $g$ vanishes
through $d$. Use the integrated horizontal shear as a clock,

$$
C(u,t)=\int_u^t p(y)\,dy=p(u)-p(t),\qquad V_n(u,t)=C(u,t)^n/n!.
$$

A transfer with the heat factors suppressed integrates
$p(t)V_n(u,t)$ to $V_{n+1}(u,t)$. We have $C(B,H)>C(d,H)$.
Choose an integer $M>1$ so large that

$$
\rho C(B,H)>C(d,H),\qquad \rho=1-1/M.
$$

Group adjacent orders $P^f_{j,m}=L^f_{j,m}+L^f_{j+1,m}$, and
likewise for $g$. This removes the alternating parity gap in positivity.
The pairs follow the same transfer recursion.

* **Upper bound for the later contribution.** The finitely many
  steps up to $P^g_M$ give a uniform bound $K$ and nothing through
  $d$. The heat multiplier is at most one and the neighbor average
  preserves constants. Induction gives
  $P^g_{M+n,m}(t)\le K V_n(d,t)$ for $d\le t\le H$.
* **Lower bound for the earlier contribution.** Use the tent
  $w_m=(M-|m|)_+$. Its neighbor average is at least $\rho w_m$,
  with equality at the peak. Every row under the tent is reached
  from a driven row at order $M$ or $M+1$. Positivity of the heat
  kernels and continuity give $P^f_{M,m}(t)\ge c w_m$ for some
  $c>0$ on $[B,H]$, by a minimum over finitely many compact intervals.
  On the support of $w$, the damping rate is at most $D=1+M^2$.
  Induction gives

$$
P^f_{M+n,m}(t)\ge c w_m e^{-D(t-B)}\rho^n V_n(B,t).
$$

Indeed drop the nonnegative earlier part of the integral, average
the tent, and use
$e^{-r_m(t-y)} e^{-D(y-B)}\ge e^{-D(t-B)}$.
The heat cost is paid **once over the elapsed time**, even for very
many transfers. The fixed strip is only a lower bound on the original
positive recursion. No modes have been removed from the equations.

At $m=1,t=H$ the lower bound eventually exceeds the upper bound
because the factorials cancel and $\rho C(B,H)>C(d,H)$. Taking
$M+n$ even removes the other summand of each pair by parity.
Subtract and apply the identification criterion.

The Lean proof proceeds through
[OrderSpread](../APulso/OrderSpread.lean) (linearity and positivity),
[TransferTime](../APulso/TransferTime.lean) (the clock and late bound),
[StripBound](../APulso/StripBound.lean) (the tent comparison), and
[FirstDifference](../APulso/FirstDifference.lean)
(`Nine.high_orders_positive` and `Nine.first_difference`).

## Every finite menu can miss

Fix $0\le s<H$ and a cap $A>0$ on the absolute background amplitude.
Choose any finite list of nonzero kicks satisfying

$$
|\varepsilon|(H-s)<1,\qquad
3|\varepsilon|<e^{-(H-s)A^2},
$$

and any finite list of coefficient indices $j$. There is **one**
nonzero $C^1$ profile $a$ with $|a|\le A$, vanishing with its derivative
outside $(s,H)$, such that

* the original force is $a'+a$ in the vertical wave and vanishes at
  both ends,
* the replay reaches $H$ and $T_a(H;\varepsilon)=0$ for every listed kick,
* $L^a_{2j,1}(H)=0$ for every listed index,
* every sufficiently small nonzero kick gives $T_a(H;\varepsilon)\ne0$.

The zero profile gives zero on the same menu. These bounds give
a common domain of existence and uniqueness for the row calculation.
For any finite list satisfying $3|\varepsilon|<1$ and the first
inequality one can take $A$ small enough.

**Construction.** For any prescribed start $r<H$ with $r\ge s$,
construct a profile zero through $r$ with a positive first departure.
For the empty menu take a positive multiple of
$\max(0,(t-r)(H-t))^2$. To add a test, take a solution $f$ of the
shorter list and another solution $g$ starting after a positive
value of $f$ but before its first possible opposing sign. If the
new readings are $x,y$ and $y=0$, use $g$. Otherwise use

$$
\frac{f-(x/y)g}{1+|x/y|}.
$$

The cap holds, the first departure stays positive and every test
in the longer list vanishes. At a fixed kick the normalized row
depends linearly on the profile. Combine the row solutions, then
use uniqueness to identify the resulting row with that of the
actual replay. The common cap gives
$e^{-\int_s^H a(t)^2\,dt}\ge e^{-(H-s)A^2}$ in the suffix existence
test. Finally apply the high-order theorem to this **fixed** pulse.

[FiniteReadings](../APulso/FiniteReadings.lean) isolates finite
elimination for linear readings on bounded pulses.
[FiniteKicks](../APulso/FiniteKicks.lean) proves the joint result
`Nine.Pulse.miss_finite_tests`. The threshold below which a given
pair separates can depend on the whole pair. There is no universal
small kick that identifies all such pulses.

This rules out factorization through a finite selection of readings.
It also rules out a finite-dimensional **linear** summary of the
profile sufficient for the whole family. Apply the same elimination
to its coordinates and compare with zero. In particular the even
coefficient functionals have infinite-dimensional span. This rank
statement alone gives no completeness theorem.

## Each even order adds information

There is a stronger rank result. **All** the functionals
$a\mapsto L^a_{2j,1}(H)$ are linearly independent even on the
bounded pulses of the preceding section. The two ends of the
time interval play different roles in our proofs. To detect an
early difference we let the order grow. To compare fixed orders
we move a positive source up to the final clock.

For $a\ge0$ zero through $r$, set $\delta=H-r$. For each $j$ there
is a constant $C_j$ depending only on $s,H,j$ with

$$
0\le L^a_{2j+k,m}(t)
\le \delta^k C_j L^a_{2j,1}(H),
\qquad s\le t\le H,\quad m\in\mathbb Z,\quad k\ge0.
$$

For $k=0$, compare all paths with one path alternating between
rows 1 and 0. At each step its heat factor is at least
$e^{-2(H-s)}$ and its share of the neighbor average is at least
half the value at the preceding chosen row. More precisely,
inductively bound every row through time $x$ by a constant times
the chosen row at $x$. The two neighbor values in the next
integral then obey that same bound at each integration time.
The chosen row at the next step has one of these chosen predecessors.
This costs at most a factor $2e^{2(H-s)}$ per step. For $k>0$
each additional integral has length at most $\delta$ and its
multipliers are at most one.

In a nontrivial finite relation take the least index $j$ with nonzero
coefficient. Use nonnegative pulses supported on $[r,H]$, positive
somewhere inside. At the horizon $L^a_{2j,1}$ is strictly positive
by propagation and parity. Divide by it and let $r\uparrow H$.
Every higher term tends to zero. This contradicts the choice of $j$.

See `Nine.Spread.short_bounds` in
[OrderComparison](../APulso/OrderComparison.lean) and
`Nine.Pulse.independent_orders` in
[IndependentOrders](../APulso/IndependentOrders.lean).
The [kernel calculation](transfer-kernels.md) constructs pulses
whose first nonzero term is cubic, quintic or seventh order.

## What is still hidden?

For $h=a-b$ nonzero on the interval, let
$\sigma=\inf\{t\in[s,H]:h(t)\ne0\}$. Any invisible difference
must take **both signs in every right neighborhood of $\sigma$**.
For example a smooth onset with a flat envelope and infinitely
many sign changes evades the head-start argument. This observation
does not make such an onset invisible.

The exact remaining question is whether the common kernel of the
measurements on $C^1([s,H])$ is trivial. Independence tests finite
relations **between the measurements**. Completeness tests for a
source killed by **all of them**. The first property leaves the
second open. The [backward kernels](transfer-kernels.md) give a
specific integral transform to investigate next.

At a single nonzero kick the [time trace](signal-return.md#how-much-of-the-measurement-matters)
lets us use a time derivative in the driven row equation. At one
clock amplitude variation counts transfers, combining all paths of
a given length. The nested integrations preserve information about
the time remaining. This explains both the gain over a finite menu
and the difficulty of turning that gain into full identification.
There is no analogue here of the common hull erasing **all** choices
of a finite word encoded by pulses with separated onsets.

There is now a precise boundary to any loss here. The family of
full velocities at this same clock determines the entire profile.
Even the signed test suffices at arbitrarily short unforced delays,
with [one prescribed amplitude per delay](coast-record.md).
The open issue is whether the signed family right at the switch
determines what the signed test will do next.
