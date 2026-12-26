# The original flow as the environment for a kick

What can the original run tell us about a run we never made?

Suppose a velocity $u$ reaches time $H$ under a projected force $f$.
Go back to $\tau\in[0,H]$, add a velocity $d$, and keep applying $f$.
Write $v$ for the edited path from $\tau$ onward. Set

$$
X(d)=W_{-1}(d),\qquad
A_u(s,t)=\int_s^t W_0(u(x))^2\,dx,\qquad
q_u(s,t)=e^{-A_u(s,t)}.
$$

**If $3X(d)<q_u(\tau,H)$, a unique edited path reaches $H$.**
The test uses only the original action **after** the kick. It requires
neither a budget on the force nor a positive switch-off reading at $H$.

Here and below we use the [periodic conventions](switch-off.md) and
$f\in C([0,H];\dot H^5)$ with state values. An [arc](../APulso/Arc.lean)
has admissible $\dot H^5$ values, is continuous in $\dot H^3$ and
satisfies the equation in each signed Fourier row from the right.
[Arc.replay](../APulso/Intrinsic.lean) constructs the suffix and
[Arc.unique](../APulso/Disturbance.lean) gives uniqueness on its interval.

## The equation for the effect

Write $w=v-u$ and $B(a,b)=-\Pi((a\cdot\nabla)b)$ with Leray
projection $\Pi$. Subtraction cancels the common force exactly. We get

$$
w(\tau)=d,\qquad
\partial_t w=\Delta w+B(w,w)+B(u,w)+B(w,u).
$$

The original velocity transports the disturbance. The disturbance
also transports the original velocity. Both interactions use the
signed field, and the disturbance has its own nonlinear term.
[Arc.disturbance_iff](../APulso/Disturbance.lean) proves the converse
as well. Given the original arc, solving this equation and adding $u$
recovers exactly a second arc with the same force.

For every $t\in[\tau,H]$ in the certified replay,

$$
|q_v(\tau,t)-q_u(\tau,t)|+
3q_u(\tau,t)X(w(t))\le 3X(d).
$$

[Arc.response](../APulso/Intrinsic.lean) gives the disturbance and
this simultaneous estimate. The [comparison proof](../APulso/CommonForce.lean)
first works on intervals where $X(w)\le 1/3$. The strict bound
$3X(d)<q_u(\tau,H)$ rules out a first contact with $1/3$. For
this comparison of two existing arcs, the common force needs no
separate norm or continuity hypothesis.

## Why the replay exists

The estimate so far concerns the part of the replay already reached.
It gives every such prefix a common positive lower bound

$$
q_v(\tau,t)\ge q_u(\tau,H)-3X(d)=\eta>0.
$$

There are three steps from this bound to existence.

1. [Local restart](../APulso/LocalForced.lean) uses the heat evolution
   of the initial field plus the heat integral of the force as the
   input to Toromi's quadratic fixed point. A bound on the initial
   $\dot H^3$ norm and $K=\sup_{[0,H]}\|f\|_3$ gives a common positive
   duration. [Spatial translations](../APulso/ForcedRegular.lean)
   recover $\dot H^5$ membership on that interval.
2. Every existing arc satisfies [Arc.h3_paid](../APulso/H3Limit.lean),
   with $\|\cdot\|_3$ the homogeneous Sobolev norm,

   $$
   q_v(s,t)^{32}\|v(t)\|_3\le \|v(s)\|_3+K(t-s).
   $$

   Toromi bounds the growth of the squared norm on an
   [attained coast](../APulso/CoastH3.lean) by $e^{64A}$. Take square
   roots and apply the triangle inequality at [integrated kicks](../APulso/PaidMesh.lean).
   On a fixed existing arc, fine meshes approximate the endpoint in
   $X$ and their discounts converge. Thus every weighted Fourier row
   converges. Lower semicontinuity of the Hilbert norm suffices.
3. With $s=\tau$ we can divide by $\eta^{32}$ uniformly in $t$.
   [forced_of_discount](../APulso/Continuation.lean) now reaches $H$
   in finitely many local restarts. At a join, the right derivative
   is supplied by the new piece.

The duration of a local step can depend on $\|u(\tau)+d\|_3$. The
radius certified in $X$ does not impose a common upper bound on this
stronger norm.

## Two questions at the horizon

For a terminal question $\phi$ define $T^f_{s,t}\phi(a)$ by starting
at $a$ at time $s$ and applying $f$ through $t$. On an attained
arc the answer is $q_u(s,t)\phi(u(t))$. For estimates extend it by
zero if there is no such arc. [forcedEndpoint](../APulso/ForcedValue.lean)
retains the difference between an absent endpoint and an actual state.

| Terminal test | What a strictly positive answer means |
| --- | --- |
| $\phi=1$ | The regular forced run reaches $t$. |
| $\phi=G$ | The regular forced run reaches $t$ and the unforced solution started there is global. |

Lean proves both equivalences in `forcedValue_pos_iff` and
`forcedSwitchOff_pos_iff`. Neither provides an example of finite-time
breakdown. On attainment the ratio
$T^f_{s,t}G(a)/T^f_{s,t}1(a)$ is the fresh switch-off reading.

The table of discounted answers to **one more kick** already contains
the first test. Its maximum over all state increments $e$ is
$T^f_{s,t}1(a)$. On attainment the unique maximizing kick is
$e=-u(t)$, since only rest has $G=1$. See
[forcedValue_peak and Arc.peak_iff](../APulso/ForcedValue.lean).
This is an exact result with unrestricted probes.

The [restart law](../APulso/ForcedValue.lean) is
$T^f_{s,H}\phi=T^f_{s,t}(T^f_{t,H}\phi)$, even at failure.
To ask about an extra kick at $\tau$, evaluate

$$
T^f_{0,\tau}\big(x\mapsto T^f_{\tau,H}\phi(x+d)\big)(a).
$$

Every $[0,1]$-valued test with Lipschitz constant at most three in $X$
retains both properties under forced evolution and kicks. The edit
changes the displayed answer from $T^f_{0,H}\phi(a)$ by at most
$3T^f_{0,\tau}1(a)X(d)$. [StableTest.edit_bound](../APulso/Tests.lean)
has no smallness or attainment premise. For two existing paths,
[Arc.weighted_observable_gap](../APulso/ArcResponse.lean) also gives
$q_u(\tau,H)|G(v(H))-G(u(H))|\le 3X(d)$.
The [mesh limit](continuous.md#discounted-questions-without-an-existence-assumption)
covers any fixed edit followed by any finite program.

## Where the force budget enters

Start instead with $u(0)=a$, $f$ and $H\ge 0$. If $r\ge 0$, $m>0$ and

$$
3\left(\int_0^H X(f(t))\,dt+r\right)\le G(a)-m,
$$

the [switch-off estimate](../APulso/Observations.lean) gives
$q_u(0,t)G(u(t))\ge m+3r$ on every actual prefix. Since $G\le1$,
the continuation argument constructs the original path. Every suffix
discount is at least the full discount. Thus every time and every
$X(d)\le r$ admits a replay, with
$q_u(0,\tau)q_v(\tau,H)G(v(H))\ge m$.
[replays_of_budget](../APulso/ForceBudget.lean) chooses one original
path before either the kick or its time is chosen.

Take the unit shear $e_2\cos x_1$ sustained by an equal constant force.
For any $H\ge1$ the raw force cost is $3H>G(a)$. Still, on the last
unit of time the suffix discount is at least $e^{-1}>1/3$. Every
kick with $X(d)\le1/9$ passes the test, in any direction.
See [Background.outside_budget](../APulso/Background.lean).

## What the scalar record misses

For $H>0$ use the two stationary backgrounds $u_\pm=\pm e_2\cos x_1$, each
sustained by its own constant force $f_\pm=u_\pm$. Each has action
$t-s$ on every interval and $G=e^{-1/2}$ at every time. At time zero
give each the same kick $d=y e_3\cos x_2$ with $0<3y<e^{-H}$.

At the new Fourier row $(1,1,0)$ the kick vanishes and so does its
self-advection. Only transport by the background contributes. The
two right derivatives of the disturbance at zero are

$$
\partial_t^+\widehat w_\pm(1,1,0)=\mp i(y/4)e_3.
$$

[Background.witness](../APulso/Background.lean) gives actual
disturbances and proves that row differs at **every sufficiently
early positive time**. Run `python3 -B examples/background.py`.
For $H=1$, $y=1/9$ the imaginary components are $-1/36$ and $1/36$.

The two original velocities differ, and the separation is in a signed
row. **Can two continuously forced paths agree at both endpoints,
agree on the entire original action and $G$ profiles, yet give
different fresh terminal $G$ after the same small kick?**

Try replacing the stationary amplitudes by $\pm b(t)$, where
$b(0)=b(H)=0$. Start with $b(t)=t(H-t)$. Test a kick with both
$e_3\cos x_2$ and $e_3\sin(x_1+x_2)$ components. The second component
puts a known signal in the [row generated by the first](../APulso/Background.lean).
Does one background amplify that signal while the other weakens it?
The next step would be to bound the effect of all the other rows on
$G$ after switch-off. The [discrete transfer example](terminal.md)
gives one way to approach that estimate.
