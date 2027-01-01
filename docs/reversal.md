# Switch off at the crossing

Two opposite shears would come to rest together at time $M$.
A common horizontal kick changes the story. The shear amplitudes
still reach zero together, **earlier** than $M$. At that instant the
force on each field is zero. A neighboring Fourier mode remembers
which shear came from which side. It drives both amplitudes through
zero and out the other side, even if we disconnect the controller
exactly there.

The signed mode was introduced in [Did we pass nine?](nine.md) as a
way to detect a vertical difference. Here the same number occurs in
the equation of motion of the shear that generated the difference.

## The experiment

On the periodic domain at viscosity one write $V=e_z\cos x$,
$W=e_x\cos y$. The controller reads $A$ and applies $F$,

$$
\begin{aligned}
 A(u)&=2\operatorname{Re}\widehat u_z(1,0,0),\\
 D(a)&=-2\operatorname{sgn}(a)\sqrt{|a|},\\
 F(u)&=(A(u)+D(A(u)))V.
\end{aligned}
$$

This is the original [square-root controller](information-loss.md#a-rule-that-forgets-the-sign).
It only acts along $V$. It reads the current field throughout the
experiment. All Navier–Stokes transport remains active.

Before editing, $u_\pm(t)=\pm(M-t)_+^2 V$. Fix $0\le s<M\le H$.
At $s$ add $\varepsilon W$ to each field. Write $u,v$ for the resulting
runs from the positive and negative branches respectively. Let $T$ be the normalized
spatial average of the vertical velocity against $\sin x\cos y$,
and let $p(t)=e^{-(t-s)}$.

**Theorem.** For every sufficiently small nonzero signed kick, both
replays exist uniquely through $H$. The following conclusions hold
for that one pair of runs.

* For every $s<t\le H$ we have $T(u(t))/\varepsilon>0>T(v(t))/\varepsilon$.
* There is a unique $\tau\in(s,M)$ at which both $A$ readings vanish.
  Before $\tau$ their signs are $+,-$. After $\tau$ they are $-,+$
  through $H$.
* The accumulated actions agree at every date. The two fresh $G$
  readings also agree and are positive throughout. For $t>s$ they
  are strictly below $G(\varepsilon p(t)W)$, even at $\tau$.
* At **any one date** in $[s,H]$, either full velocity determines its
  entire regular trajectory on the interval under this law. Even
  competitors starting outside this family are allowed.
* Switch off at $\tau$. For every sufficiently short positive coast
  the signs are again $-,+$. Both unforced futures are global.

The kick threshold may depend on the chosen finite horizon. The
short-delay assertion after actual switch-off makes no claim about
the signs after a long coast.

The combined statements are `Feedback.reversal`,
`Reversal.visible` and `Reversal.recovers` in
[Reversal](../APulso/Reversal.lean), `ZeroCrossing.unique` in
[CarryZero](../APulso/CarryZero.lean) and `Reversal.switch` in
[CrossingCoast](../APulso/CrossingCoast.lean). All theorem names
below use the `APulso` namespace and, unless indicated otherwise,
`Feedback`.

## The return from the neighboring mode

Write $A(t)=A(u(t))$. The horizontal shear remains $\varepsilon p W$.
Its interaction with the vertical field couples row $(1,m,0)$ to
its two neighbors. The equation of row zero gives the exact identity

$$
 A'(t)=D(A(t))-2\varepsilon p(t)\,T(u(t)).
$$

The factor two comes from reading a real cosine amplitude. In the
positive experiment the returning term is negative for **either**
sign of the kick, since it equals $-2\varepsilon^2 p(t)(T/\varepsilon)$.
See `Evolves.amplitude_law` in [CarryRows](../APulso/CarryRows.lean).

To justify that sign despite the feedback, condition on the commands
actually issued along the edited path. Run the scalar heat equation
with those commands, starting at the same vertical amplitude. Call
its solution $b$. The full family of vertical Fourier deviations from
$bV$, divided by $\varepsilon$, satisfies the
[bounded row equations](../APulso/RowSystem.lean). Let $Z$ bound their
moduli. The central row gives $|A-b|\le2|\varepsilon|Z$. Comparison
with the original amplitude $a$ gives
$|A(t)-a(t)|\le 2|\varepsilon|^2 Z(t-s)$ because the drift is decreasing.
These estimates control the change of source in the row equations.

In particular put $I(t)=p(t)a(t)/4$ and $\gamma=2|\varepsilon|(t-s)<1$.
The error satisfies

$$
\left|\frac{T(u(t))}{\varepsilon}
      -\int_s^t e^{-2(t-x)} I(x)\,dx\right|
\le \frac{\gamma}{1-\gamma}\int_s^t |I(x)|\,dx .
$$

The error includes the change of command and all transfers back into
the measured row. Since $a$ is one-sided, the direct term has magnitude
at least $e^{-2(t-s)}\int_s^t |I|$. The same positive integral appears
on both sides, so even dates arbitrarily close to $s$ are covered by
the single sufficient condition

$$
0<|\varepsilon|<\frac{e^{-2L}}{4L},\qquad L=H-s.
$$

See `carry_accuracy` in [CarryEstimate](../APulso/CarryEstimate.lean) and
`carry_sign` in [CarrySignal](../APulso/CarrySignal.lean). This condition
is for the sign on attained paths. Existence is addressed below.

Strict scalar comparison gives $A(u(t))<(M-t)_+^2$ for all $t>s$
in the interval. In particular it is already negative at $M$.
After the first zero, compare with the resting scalar solution.
The strictly negative return makes another zero impossible. The same
argument with signs reversed, or reflection, gives the other branch.
The strict comparison in [EraseCrossing](../APulso/EraseCrossing.lean)
also works at the last attained clock. It integrates on a left
neighborhood of any putative contact, where continuity retains a
strict input gap. [CarryZero](../APulso/CarryZero.lean) supplies the
shared crossing.

At $\tau$, $A=0$ and $F=0$ but the right derivative of the positive
branch's amplitude is $-2\varepsilon p(\tau)T(u(\tau))<0$.
The other right derivative is positive. These are also the derivatives
of the fresh unforced flows at their own time zero. The Fourier
equations at the switch have identical right sides before and after
cutting the command. This last step is reusable for any prescribed
force that vanishes at the chosen clock
([same_rate](../APulso/CrossingCoast.lean)).

## What would have to disappear for two fields to merge?

Here the kick may have **any nonzero size**. Suppose two regular
solutions of the same feedback law start apart and first meet at
$J>s$. Only one is required to start at $cV+\varepsilon W$. Then

$$
 A(u(J))=0,\qquad T(u(J))=0 .
$$

In particular a crossing of the controlled amplitude with nonzero
slope cannot be an erasure of the state. This is a necessary condition.
It does not assert that simultaneous silence ensures a merger.

**Why the slope matters.** If either the amplitude or its limiting
derivative at first contact were nonzero, one would have
$|A(u(t))|\ge c_0(J-t)$ on a final interval for some $c_0>0$.
See [EraseSlope](../APulso/EraseSlope.lean). The square-root law
then bounds the negative contribution of the command difference
to the difference energy by a rate
$\ell(t)=4/\sqrt{c_0(J-t)}$. One amplitude suffices for the bound
even if the other crosses zero. It follows by multiplying the
difference of square roots by their sum and treating opposite signs
separately ([EraseGain](../APulso/EraseGain.lean)).

In the [backward uniqueness argument](information-loss.md#proof-of-backward-uniqueness)
let the frequency threshold satisfy $q'=(K+2\ell)q$, with $q(s_0)\ge1$
at the beginning $s_0$ of the final interval. The controller only acts
at squared frequency one. There $(1-q)$ is nonpositive, and the new
$2\ell q$ term absorbs the lower bound on the work of the controller.
We charge the rate itself. Squaring it would lose integrability.
The threshold stays finite up to $J$, and the same finite-row
contradiction rules out merger. See [EraseBarrier](../APulso/EraseBarrier.lean).

So a first meeting requires zero amplitude and zero limiting derivative.
The equation for $A$ now gives the required silence of $T$.
[EraseMeeting](../APulso/EraseMeeting.lean) proves
`Evolves.first_contact_silent` and `Evolves.merger_requires_silence`.
By [Evolves.determined](../APulso/Reversal.lean), knowing that $T$
is nonzero just at the zeros of $A$ suffices to exclude *any* other
regular past on this interval.

## Why both scalar records agree

Reflect the vertical part of the velocity about the common horizontal
carrier $w=\varepsilon p W$, sending $w+z$ to $w-z$. Vertical
velocities here are independent of the vertical coordinate and cannot
advect one another. The projected nonlinear term on these paths is
linear in $z$, and the controller is odd. Uniqueness therefore
identifies the second solution with the reflected first one.

Orthogonality in each row preserves the Wiener norm and hence action.
At every observation repeat the reflection on the fresh unforced
coasts. The same mass comparison in both directions gives equality
of $G$. This symmetry needs no smallness of the common kick on
attained paths. In our experiment $T\ne0$ guarantees a nonzero vertical
part, so [planar comparison](../APulso/PlanarReading.lean) gives
strictly smaller $G$ than for the carrier alone. See
[CarryReflection](../APulso/CarryReflection.lean) and
[CarrySymmetry](../APulso/CarrySymmetry.lean).

## Construction through the crossing

The controller has unbounded gain near zero. Applying a Lipschitz
existence theorem directly to it would miss the difficulty at the
very instant of interest. Instead use the returning term as the
unknown continuous function $r$.

1. **Solve the scalar problem.** For $a(s)=c$ solve
   $a'=D(a)+r$. Replace $\sqrt{x}$ in the drift by
   $\sqrt{\max(x,0)+\eta^2}$. These decreasing Lipschitz approximations
   have uniform drift error at most $4\eta$. With Lipschitz bound
   $K=4/\eta$, add $Ka$ to both sides and use rate-$K$ heat response.
   The resulting map contracts by $1-e^{-KL}$. For the decreasing
   exact drift a source error $\delta$ changes the path by at most
   $L\delta$, by [scalar comparison](../APulso/CarryScalar.lean).
   The approximate solutions are uniformly Cauchy. Pass to the limit
   in the integral equation. See [DampedStep](../APulso/DampedStep.lean),
   [DriftApprox](../APulso/DriftApprox.lean) and
   [DriftSolution](../APulso/DriftSolution.lean).

2. **Issue a trial command.** Prescribe $(a+D(a))V$.
   The unedited heat reference solves $b'=-b+a+D(a)$, $b(s)=c$.
   Thus $a-b$ solves the unit-rate heat equation with input $r$ and
   zero initial data. Both $a$ and $a-b$ have gain at most $L$ in
   the uniform norm. For $\|r\|_\infty\le d$, $|b|\le |c|+2Ld$.
   [TrialCommand](../APulso/TrialCommand.lean) controls this reference
   even when the trial crosses zero.

3. **Run the actual fluid under that prescribed command.**
   Add the kick and use Toromi comparison along $bV$.
   For $B\ge|c|+2Ld$, the sufficient price
   $3|\varepsilon|<e^{-LB^2}e^{-B^2/2}$ ensures attainment
   through $H$ and positive fresh $G$ at every date. The factors
   bound the original heat reference's discount and fresh reading
   from below. See [TrialReplay](../APulso/TrialReplay.lean).

4. **Feed back what happened.** Send $r$ to
   $-2\varepsilon p\, T$. On $\gamma_0=|\varepsilon| L<1/2$,
   [CarryLipschitz](../APulso/CarryLipschitz.lean) bounds the gain
   from $b$ to $T$ by $\gamma_0$. The output has norm at most
   $2|\varepsilon|\gamma_0 B$. Choose this at most $d$.
   The gain around the whole loop is at most $4\gamma_0^2<1$.
   [PathFixed](../APulso/PathFixed.lean) gives the fixed point.
   There the discrepancy of the actual $A$ from the planned $a$
   solves the homogeneous unit heat equation from zero. Thus the
   command is exactly $F(u)$.
   See `Reserve.evolve` in [TransportLoop](../APulso/TransportLoop.lean).

For any fixed $d>0$ these inequalities hold for all sufficiently
small nonzero kicks. The realized commands are continuous in
$\dot H^5$. [Forward uniqueness](../APulso/EraseUnique.lean) holds among
**all regular solutions**, including those outside the construction.
The command difference paired with the state difference on each
weighted row is bounded above by the squared row difference since
$D$ decreases. [EraseEnergy](../APulso/EraseEnergy.lean) combines this
one-sided estimate with the bilinear bound and heat dissipation.

## How early does the crossing occur?

Take $s=0$, $M=1$, $H=9/8$, $\varepsilon=1/128$.
[ReversalExample](../APulso/ReversalExample.lean) proves the experiment
with $d=1/32$, $B=9/8$. It certifies $\tau\in(0,1)$.

In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/reversal.py` for a **numerical estimate**.
The [script](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/reversal.py) retains rows $1$ through $N$
and sets the next to zero. Writing the positive-$x$ Fourier coefficients
as $(-i)^m h_m$ gives $h_0=A/2$, $h_1=T$ and, for $m\ge1$,

$$
 h'_m=-(1+m^2)h_m+\frac{\varepsilon e^{-t}}2(h_{m-1}-h_{m+1}).
$$

Use $z=\sqrt{A}$ before the first zero. Then
$dt/dz=-z/(z+\varepsilon e^{-t}T)$. Step in $x$ with $z=(1-x)^3$
to resolve the crossing without stepping the square root across zero.
The script tracks $1-z-t$ directly to retain the small advance.
Varying resolution from two rows and 512 steps to eight rows and
4096 steps gives the following common displayed values.

| Quantity | Estimate |
| --- | ---: |
| Crossing $\tau$ | $0.999993680142$ |
| Signed test at $\tau$ | $1.1539655\times10^{-4}$ |
| Right derivative of $A$ there, controller on or off | $-6.6331700\times10^{-7}$ |

Agreement across resolutions does not certify the digits.

**Open question.** Is the advance governed by the direct heat
response evaluated at the *old* merger time?

$$
\lim_{\varepsilon\to0}
 \frac{1-\tau_\varepsilon}{\varepsilon^2\log(1/\varepsilon^2)}
 \stackrel{?}{=}
 C=e^{-1}\int_0^1 e^{-2(1-t)}\,\frac{e^{-t}(1-t)^2}{4}\,dt
 =\frac{e^{-3}(2e-5)}4 .
$$

The motivation is the factor
$\varepsilon e^{-t} T/(z+\varepsilon e^{-t}T)$ in the equation
for the advance as $z$ falls from one to zero. Replacing
$\varepsilon e^{-t}T$ by $\varepsilon^2 C$ near zero suggests a
logarithm. The script checks a more sensitive numerical prediction.
For $Q_\varepsilon=(1-\tau_\varepsilon)/\varepsilon^2$, the difference
$(Q_{\varepsilon/2}-Q_\varepsilon)/\log 4$ runs from $0.00543360$
to $0.00543380$ over successive halvings starting at $1/128$.
The last value agrees to the displayed precision with a run using
twelve rows and 16384 steps. The candidate $C$ is approximately
$0.00543381$.

A place to begin is [carry_accuracy](../APulso/CarryEstimate.lean).
It controls the normalized receiving row. One still needs to control
the time corresponding to a moving value of $z$ down to the scale
of $\varepsilon^2$. The proposed limit and numerical timing estimates
are outside the Lean results.
