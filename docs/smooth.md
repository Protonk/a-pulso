# When does an arc give a smooth periodic solution?

Fix a smooth divergence-free initial velocity and a prescribed,
jointly smooth force on the three-dimensional torus. The force may
have a mean and a gradient part. Allow no kicks.
**On a fixed closed interval, a smooth periodic solution
exists exactly when the projected arc below reaches the end.**
Smoothness here includes all mixed derivatives of velocity and
pressure, continuous up to both ends, with one-sided time derivatives
there. Both fields are periodic as required by
[Fefferman’s statement and its Errata](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf).
Lean checks the equivalence in the projected equation. The change of
units and reconstruction for a general force below are by hand.
The [periodic breakdown test](periodic.md) checks the change of units
and the passage from physical fields to an arc in a special case.
Attainment is a further question for the given data.

## What the Lean statements require

[The arrival theorem](../APulso/SmoothArrival.lean) takes a positive
interval length, a spatially smooth initial state and a projected
force whose synthesized field is jointly smooth. The endpoint is present
if and only if some state path from that datum supplies the
[periodic pair](../APulso/SmoothArc.lean). The latter assertion asks
for the physical equations, joint smoothness, reality, incompressibility,
periodicity and the canonical pressure with mean zero. Its hypotheses
contain no arc equation or continuity in the third-order norm.
The Fourier sums are complex-valued with vanishing imaginary parts.

1. [Translate before taking a coefficient](../APulso/ModeShift.lean).
   A translation multiplies mode $k$ by a phase. Differentiate this
   identity under a bounded [integral on the period cube](../APulso/ExtractMode.lean).
   Spatial derivatives yield powers of the frequency. Differentiating
   in time gives coefficients of the next derivative. This obtains the
   [input bounds](../APulso/PhysicalRows.lean) from physical smoothness.
2. On arrival, [each heat equation](../APulso/ArcOrders.lean) pays for two
   frequency powers. Convection costs one. Starting with the bounded
   sum of row lengths gives every spatial order. [Integrating the row
   law](../APulso/ArcTime.lean) recovers its left derivative at the final
   date. [The full convolution](../APulso/RowConvection.lean) and
   [the equation](../APulso/ArcMomentum.lean) then give every time order.
3. [Sum on the closed slab](../APulso/JointSeries.lean). Each joint
   directional derivative is another series of the same kind.
   The [pressure multiplier](../APulso/RowSymbols.lean) acts on
   advection before projection. Projecting first would lose the gradient.
4. Conversely, apply the translation argument to the velocity of
   the pair. Summing its [weighted rows](../APulso/RowsH3.lean) gives
   the required strong continuity. [Extract the momentum equation](../APulso/RecoverEquation.lean)
   at each frequency to finish the arc.

The representation is important. Both inputs and the velocity are
mean-zero solenoidal states in the paper’s units. Starting with arbitrary
physical data requires the following steps.

## Change units

Start with unit periods, viscosity $\nu>0$, position $X$ and time $T$.
Put $c=2\pi$, $x=cX$ and $t=c^2\nu T$. Use $U,P,F$ for velocity,
pressure and force in the [paper’s units](../paper/A-PULSO.pdf#nameddest=ap-state).
The original fields at $(T,X)$ are
$$
 c\nu U(t,x),\qquad c^2\nu^2 P(t,x),\qquad c^3\nu^2 F(t,x).
$$
Every term in the original momentum equation acquires the factor
$c^3\nu^2$. Dividing it out leaves viscosity one. Write $[0,H]$ for
the rescaled interval, with $H>0$. Thus we seek
$$
 U_t+(U\cdot\nabla)U=\Delta U-\nabla P+F,\qquad
 \operatorname{div}U=0,\qquad U(0)=U_0 .
$$

## Determine the mean before solving for the fluctuations

Let brackets denote the spatial average. At each date split
$$
 F=h+\nabla\chi+\Pi F,\qquad h=\langle F\rangle,\qquad
 \Delta\chi=\operatorname{div}F,\qquad \langle\chi\rangle=0 .
$$
Here $\Pi$ drops the mean and projects each other Fourier row onto
the plane perpendicular to its key. These formulas preserve smoothness.
For instance $\chi_k=-i k\cdot F_k/|k|^2$ for $k\ne0$, and time
derivatives commute with these spatial multipliers.

Averaging the equation gives $m'=h$ for the velocity mean. Convection
is a divergence, and the Laplacian and periodic pressure gradient also
average to zero. Given initial velocity $U_0$, set
$$
 m(0)=\langle U_0\rangle,\qquad b(0)=0,\qquad b'=m.
$$
This fixes the translation. The [affine pressure](acceleration.md) of
§1.12.9 would allow a different mean acceleration on the cover.

Ask for an [arc](../APulso/Arc.lean) from $a=U_0-m(0)$ with force
$$
 f(t,y)=(\Pi F)(t,y+b(t)).
$$
Given a smooth physical solution, set $u(t,y)=U(t,y+b(t))-m(t)$.
The chain rule cancels transport by $m$. Projecting gives
$u_t=\Delta u-\Pi((u\cdot\nabla)u)+f$. Smoothness supplies the
$H^5$ states, $H^3$ continuity and right row derivatives required
of the arc.

Conversely, suppose this arc reaches $H$.
[§1.28.3](../paper/A-PULSO.pdf#nameddest=ap-which-derivatives-belong-to-coast)
gives joint smoothness through both endpoints and the smooth periodic
pressure $p$ for the projected input, normalized to mean zero. Put
$$
 U(t,x)=m(t)+u(t,x-b(t)),\qquad
 P(t,x)=p(t,x-b(t))+\chi(t,x).
$$
The time derivative contributes $-m\cdot\nabla u$, cancelling the
extra convection. In $-\nabla P+F$ the two gradients of $\chi$
cancel and $h$ supplies $m'$. This recovers the original equation
and initial velocity. Any smooth function of time may be added to
the pressure. For a smooth extension beyond either endpoint, apply
the [shrinking cutoffs of §1.28.5](../paper/A-PULSO.pdf#nameddest=ap-give-release-smooth-past)
to the successive time derivatives there, on the exterior side.
Such extensions need satisfy no equation outside the interval.

## What can fail at a switch?

What if smoothness is known only for the projected force? From rest take
$F=|t-H/2|\nabla\sin x_1$. The projected force and velocity vanish.
Yet the pressure difference between $x_1=\pi/2$ and $x_1=0$ is
$|t-H/2|$. No choice of pressure mean repairs its corner.

Even for a projected force, continuity in $H^5$ alone is too little.
Take $f=|t-H/2|e_2\cos x_1$ from rest. The shear amplitude satisfies
$a'+a=|t-H/2|$. Its second derivative fails to exist at the midpoint.
All spatial orders are available throughout.

Now start a fresh coast at $H$ from a smooth forced solution. Each
piece is smooth up to the join. In the translated coordinates the right
velocity derivative minus the left there is $-f(H)$, using the force
just before the cut. Switch off $F=\nabla\sin x_1$ from rest and the
velocity stays zero while the pressure difference above jumps from one
to zero. Switch off a spatially constant force $F=e_1$ from rest and
the projected motion is again zero. This time the pressure can stay
zero while the laboratory velocity $\min(t,H)e_1$ has a corner.
If the full force and all its time derivatives vanish at the cut,
extension by zero is smooth and the argument applies across the join
for as long as the continuation exists.

## Which infinite-time question?

For one fixed input, [uniqueness](../APulso/Disturbance.lean) makes arcs
on all finite horizons agree on overlaps. Their mean-zero pressures
agree too. The [constant-one test](../APulso/ForcedValue.lean) detects
attainment. Positivity of the test with $G$ additionally asks for a
global unforced future.

**Clay B** asks for a global smooth solution for every such initial
velocity with zero force. By [§1.1.2](../paper/A-PULSO.pdf#nameddest=ap-fresh-clock),
$G(a)>0$ means infinite unforced lifetime.
[The unforced theorem](../APulso/UnforcedPair.lean) identifies this
positivity for a smooth state with the same canonical pair solving the
equation on every closed prefix, including the initial date. Thus B
amounts to positivity for every smooth state. Toromi’s
[smooth_at and smooth_breakdown_iff](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/LifetimeSmoothing.lean)
let us equivalently ask for it on all states. Every positive attained
unforced date gives spatially smooth data. Restarting there would
preserve a finite remaining lifetime if one existed. This gives no
smoothness guarantee at the original initial date for rough data.

**Clay D** asks for one admissible periodic datum and force with no
global smooth solution. One missed finite horizon for the transformed
data suffices. Conversely, if all horizons were attained for those
data, the reconstruction would give a global solution. Neither
question is settled here.

Condition (9) requires rapid time decay of every mixed force derivative.
It survives the change of units, projection and translation above.
Indeed each time derivative decays rapidly in every spatial Sobolev
norm, projection is bounded there and $m$ and all its derivatives
are bounded by integrability and decay of $h$. Differentiating the
shift therefore costs only bounded factors and spatial derivatives.
Sobolev embedding recovers pointwise decay. In particular
$W_{-1}(f)\le 5\|f\|_1$ is integrable by §1.1.4.

The [force hypotheses of §1.12](acceleration.md) hold for the smooth
shear $F=a(t)e_2\cos x_1$ with
$a(t)=e^{-t}\sin(e^t)$. Its $W_{-1}$ size is at most $e^{-t}$.
Yet $a'=\cos(e^t)-a$ equals one at $t=\log(2\pi n)$ for every
positive integer $n$. This force fails (9). From rest it gives a
global smooth shear with amplitude
$e^{-t}\int_0^t\sin(e^s)\,ds$ and zero pressure.

**Can checking more derivatives fix the test?** Pick any integer
$m\ge1$ and use $a_m(t)=e^{-mt}\sin(e^t)$. Its $k$th derivative
is a sum of constant multiples of
$$
 e^{(j-m)t}\sin^{(j)}(e^t),\qquad 0\le j\le k.
$$
The coefficient at $j=k$ is one. Indeed differentiating the sine
factor is the only way to raise $j$. Through order $m-1$ every term
decays exponentially. At order $m$ the derivative is
$\sin(e^t+m\pi/2)$ up to an exponentially small error. Taking
$e^t=2\pi n+(1-m)\pi/2$ as $n\to\infty$ makes the derivative
tend to one. We can put the first
failure of (9) one order beyond any finite list of tests.

Now multiply the force by a smooth cutoff equal to one through $H$
and zero from $H+1$. The new input satisfies (9). Both give exactly
the same motion through $H$.

This cutoff works for **any** smooth projected force prescribed on
$[0,H]$. First extend past $H$ by the endpoint construction above,
project again to keep the state constraints, then taper to zero.
The resulting force satisfies (9) after changing units back.
Thus a missed finite horizon for smooth data and a smooth prescribed
force would already suffice for D. This observation produces no miss.
A kick or a drive that is only continuous needs separate analysis.

The [Lean exercise](../paper/onboarding/Smooth.lean) checks smoothness
and the decay failure of the scalar coefficient for $m=1$. It also proves that
agreement of two prescribed forces on $[s,H)$ preserves the forced
endpoint, including its absence. The cutoff construction and the
reconstruction of physical fields above are hand arguments.
