# Can the flow itself lose information?

Suppose the rule for what happens next is completely known. Can two
different pasts arrive at **exactly the same velocity** and stay
indistinguishable after switch-off?

For regular solutions with a common prescribed force, no. If the force
is computed from the current velocity, yes. Even forward uniqueness and
continuous realized commands allow exact merger. We can make this happen
for **every transverse kick amplitude**. The same experiment with the
original commands recorded and replayed gives the opposite outcome.

## Where a merger has to pay

Let $u,v$ be regular arcs attained on $[s,H]$, with applied projected
forces $f,g$. Suppose for some finite $C$ and every $s\le t<H$,

$$
\|g(t)-f(t)\|_{\dot H^2}^2\le C\|v(t)-u(t)\|_{\dot H^3}^2.
$$

Then $u(H)=v(H)$ implies $u=v$ throughout the interval. Only a bound
along the two realized paths is needed. In Lean the left side is
tested on every finite set of Fourier rows. For a merger from distinct
states, **every** proposed $C$ fails at some time on a finite set of
rows. In particular two runs under the same prescribed force cannot
merge. A Lipschitz response from $\dot H^3$ to $\dot H^2$ on the states
visited would exclude merger too.

See `Arc.backward_of_cost`, `Arc.collision_cost` and `Arc.backward_unique`
in [LossArc](../APulso/LossArc.lean).
Together with forward uniqueness, [Arc.terminal_eq_iff](../APulso/FeedbackReplay.lean)
says that a common unforced continuation preserves both equality and
inequality of full velocities for as long as both are attained.
A signed projection can still change from equal to unequal. That is
the possibility in [the one-clock question](coast-record.md#the-remaining-single-clock-problem).

### Proof of backward uniqueness

With $r_k=|k|^2$, put $z_k=r_k(\widehat v_k-\widehat u_k)$.
Then $z_k'=-r_kz_k+b_k$, where $b$ includes the difference of both
the nonlinear terms and the applied forces. Toromi's bilinear estimate,
bounded $\dot H^3$ norms on the compact interval and the hypothesis give

$$
\sum_{k\in S}|b_k|^2\le K D,\qquad
D=\sum_k r_k|z_k|^2=\|v-u\|_{\dot H^3}^2
$$

for every finite $S$ and some $K>0$. Write $D_S$ and $E_S$ for the
partial sums of $r_k|z_k|^2$ and $|z_k|^2$. If a row $j$ differs
initially, take $q(s)=(D(s)+1)/|z_j(s)|^2$. Evolve $q'=Kq$ and
$p'=(2q-K)p$ with $p(s)>0$. Completing a square in each row yields

$$
\frac{d}{dt}\big[p(D_S-qE_S)\big]\le Kp(D-D_S).
$$

For $j\in S$ the quantity in brackets starts at most $-p(s)$.
If the fields agree at $H$, it ends at zero. Integrate first, then
exhaust the rows. The integrated right side tends to zero by dominated
convergence, a contradiction. Restarting at any earlier time proves
the claim on the entire interval. No division by a distance near the
putative merger enters the argument. The general row estimate is
[Backward.initial_zero](../APulso/LossBarrier.lean).

For a known schedule one can now remove the last translation or coast
and repeat (`History.events_backward`). For a common force, all discounted
terminal single-kick replies also identify the entire arc (`Arc.probes_iff`).
The [peak of the table](background.md#two-questions-at-the-horizon)
locates the final velocity. See [LossTransport](../APulso/LossTransport.lean).

**Precision matters.** Opposite frequency-$N$ shears of initial
$W_{-1}$ mass $R$ have equal action and fresh $G$ profiles. Their
$W_{-1}$ gap is $2R e^{-N^2t}$. After any prescribed positive wait,
that gap and the difference of **every** numerical discounted
continuation payoff can be arbitrarily small together, with the
initial gap fixed at $2R$. Each finite-time field gap remains positive.
The payoff uses zero for a missing endpoint. This comparison does
not include a separate attainment bit.
See [Shear.coast_fading](../APulso/LossPrecision.lean).

## A rule that forgets the sign

Write $V=e_z\cos x$, $W=e_x\cos y$ and read
$A(u)=2\operatorname{Re}\widehat u_z(1,0,0)$. Start with the controller

$$
F(u)=\left(A(u)-2\operatorname{sgn}(A(u))\sqrt{|A(u)|}\right)V.
$$

On $u=aV$, the linear term pays for the heat decay, and the
nonlinearity vanishes. The scalar equation
$a'=-2\operatorname{sgn}(a)\sqrt{|a|}$ is forward unique. Its drift
is decreasing, so squared differences cannot increase. An arbitrary
regular solution from a shear also stays a shear. Its realized command
acts only along $V$, where the scalar forced heat equation supplies a
solution with that same command. Prescribed-force uniqueness applies.

Choose a merger date $M>0$. The two paths

$$
u_\pm(t)=\pm(M-t)_+^2 V
$$

differ up to $M$, meet at rest, and stay there. Action and fresh $G$
agree at every date. From $M$ onwards all discounted terminal tests
agree too. The commands are continuous in $\dot H^5$, but the ratio
of the force difference to the field difference is unbounded near
the meeting. The same **rule** issues different **commands**.
See `Feedback.collision`, `scalar_agreement`, `all_replies` and
`near_merger` in [LossFeedback](../APulso/LossFeedback.lean).

## Same unedited runs, same kicks, two answers

To control what happens away from the original shears, choose one
specific controller for the comparison. In Toromi's convention $B(u,u)$
is the projected quadratic term on the **right** of the evolution
equation. Set

$$
F_{\rm live}(u)=F(u)-B(u,u).
$$

This is a deliberate cancellation of advection. On either unedited
shear, $B=0$, so no command changes. Give both runs the same kick
$\varepsilon W$ at $0\le s<M$. Read at $H\ge M$.

| What runs after the kick? | What reaches $H$? |
| --- | --- |
| The commands $F_{\rm live}(u_\pm(t))$ recorded before editing either path | The signed tests differ for every sufficiently small nonzero kick. |
| The controller $F_{\rm live}$ applied to the current edited state | For every real $\varepsilon$, the two full velocities and discounts agree. |

In the first experiment the kick advects opposite vertical shears.
Their difference has a positive start, so the
[first-difference theorem](one-clock.md#a-head-start-is-enough) applies
([FrozenFeedback](../APulso/FrozenFeedback.lean)). The recorded
commands for the two histories are different from each other.

In the second experiment the two solutions are exactly

$$
v_\pm(t)=\pm(M-t)_+^2 V + \varepsilon e^{-(t-s)}W.
$$

The law gives forward uniqueness among regular arcs. The measured
amplitude satisfies the same decreasing scalar law, and the other
differences satisfy the heat equation once the scalar commands agree.
On these solutions the compensating term consists of two sine waves.
Each realized command is continuous in $\dot H^5$
([LiveRegular](../APulso/LiveRegular.lean)). This admissibility statement
is for the displayed paths. We make no such claim for the map
$u\mapsto B(u,u)$ on an arbitrary $\dot H^5$ ball.

The signed tests vanish throughout the second experiment. The full fields
differ until $M$, then only the same horizontal shear remains. The two
histories agree in accumulated action even before they meet.
Consequently **no common unforced coast can recover the sign from those
endpoints**. See `Feedback.Live.unique` and `Feedback.live_endpoints`
in [LiveFeedback](../APulso/LiveFeedback.lean). The joint statement
[Feedback.recorded_vs_live](../APulso/FeedbackReplay.lean) matches
the original paths, the recorded commands and both edited starting states.

## Tilt the kick

Keep the controller running, and add $\delta V+\varepsilon W$ at $s$
with $|\delta|<(M-s)^2$. The new extinction dates are
$s+\sqrt{(M-s)^2\pm\delta}$. At any $H>s$,

$$
\begin{aligned}
v_+(H)=v_-(H)&\iff |\delta|\le (H-s)^2-(M-s)^2,\\
e^{-A_+(s,H)}=e^{-A_-(s,H)}&\iff\delta=0.
\end{aligned}
$$

Here $A_\pm(s,H)$ is the action accumulated since the kick.
At $H=M$ any allowed nonzero tilt reveals the sign in the field.
If we wait with the controller running, both vertical components
can die. The branch with the larger starting magnitude has already
spent more action. Disjoint Fourier supports give
$W_0(v)=|a(t)|+|\varepsilon|e^{-(t-s)}$, so its lead is strict on
an initial interval and cannot reverse. See `Feedback.live_tilt`,
`Live.tilt_iff` and `Live.tilt_weight_iff` in
[LiveTilt](../APulso/LiveTilt.lean).

Switching off at $M$ and then waiting is different. The fields that
were distinct at the switch remain distinct on every common attained
coast by backward uniqueness.

Run `python3 -B examples/switch_record.py`. The
[example](../examples/switch_record.py) takes $s=0$, $M=1$. It
first switches at $1$ and uses the [one-kick protocol](coast-record.md).
The recorded columns evaluate the uniform error estimate through transfer
one. The live gap is exactly zero. Then the example changes the switch
date itself. With $\delta=1/4$ and $\varepsilon=1/8$ the vertical gap
is about $0.01393$ at $1$, zero at $1.125$, and the discount gap still
has magnitude about $0.222$ at $1.125$. The displayed numbers are
floating-point evaluations. The identities and inequalities above are
proved in Lean.

## What does the cancellation buy?

Remove the compensating term and leave only $F$ running. The original
paths and commands are unchanged. Can the horizontal kick transport
the sign into another row **before** the controller extinguishes the
measured amplitude? The scalar equation now receives the projection of
$B(u,u)$. Start with the equation for the driven rows in
[RowSystem](../APulso/RowSystem.lean) and the decreasing drift in
[LossFeedback](../APulso/LossFeedback.lean). One would need to justify
existence through the merger region and control the effect of those
rows on the measured amplitude. Neither the frozen replay nor the
compensated calculation settles this case.
