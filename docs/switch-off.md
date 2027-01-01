# If we switch off now

At time $t$ a forced flow has velocity $v(t)$. Let it run from there
with zero force. Is that new strong solution global? How much can the
answer change when we move the switch-off time?

## The reading at a state

Use [Toromi's conventions and lifetime results, §§1–4](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/paper/lifetime-observable.rst).
Viscosity is one on the three-torus of side $2\pi$ with normalized volume.
A state is real, solenoidal, mean zero and in $H^5$. Write $S_s a$ for
the unforced velocity at physical time $0\le s<T_a$, where $T_a$
is its maximal lifetime. Count both signed Fourier rows and use
the Euclidean norm on each coefficient. Set

$$
W_j(u)=\sum_{k\ne 0}|k|^j|\widehat u(k)|,\quad
I_a(s)=\int_0^s W_0(S_r a)^2\,dr,\quad
G(a)=\inf_{0\le s<T_a} e^{-I_a(s)}.
$$

$G(a)\in[0,1]$ is positive exactly when $T_a=\infty$. Thus $G(v(t))$
answers the switch-off question independently of any later force.

Before asking that question at a requested horizon, did the forced
flow get there? For the [two terminal tests](background.md#two-questions-at-the-horizon),
the constant one gives a positive discounted answer exactly on
attainment. Testing with $G$ gives a positive answer exactly on
attainment followed by a global unforced future. An absent endpoint
has no fresh switch-off reading.

## What a kick can change

Start at $a$ with action $A=0$. A **coast** of duration $h$ from $u$
requires $0\le h<T_u$, takes the state to $S_hu$ and adds $I_u(h)$
to $A$. A **kick** adds a state $d$ to the velocity at fixed time and
fixed action. Write $p=e^{-A}$ and $Q=pG(u)$ at each stage.

Toromi's [restart law](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/LifetimeRestart.lean#L46)
$G(S_hu)=e^{I_u(h)}G(u)$ makes $G$ nondecreasing along a coast.
The discount cancels this growth exactly, so $Q$ stays constant.
At kick $i$, denote the two states by $u_i^-$ and $u_i^+=u_i^-+d_i$.
The weight $p_i$ includes **all** coasts through the kick. Write
$\Delta Q_i=Q_i^+-Q_i^-$. For any finite history ending at $b$,

$$
pG(b)-G(a)=\sum_i p_i\big(G(u_i^+)-G(u_i^-)\big),
$$

$$
|pG(b)-G(a)|\le \sum_i |\Delta Q_i|
\le C:=3\sum_i p_i W_{-1}(d_i).
$$

The identity telescopes. The last inequality applies Toromi's
[`observable_lipschitz`](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/LifetimeComparisonLaw.lean#L50)
at each jump. Toromi pays this price to change
a comparison path at a join. Here the physical velocity jumps and the
next coast starts from the new field. Variation counts the ordered
interventions, even at a shared clock. A kick immediately followed by
its inverse cancels in the signed sum and incurs both charges.
[Pulse.lean](../APulso/Pulse.lean) checks `History.balance`,
`bound_by_variation` and `variation_le_cost`.

**A strict margin controls the unforced tail.** If $m=G(a)-C>0$,
then $pG(b)\ge m$ gives $T_b=\infty$. For every $\tau\ge0$,

$$
m\le pG(b)\le e^{-A-I_b(\tau)},\qquad
A+I_b(\tau)\le -\log m .
$$

[Budget.lean](../APulso/Budget.lean) checks this as `History.switchOff`.
In practice a certified lower bound $L\le G(a)$ suffices. If $C<L$,
use $L-C$ as the margin. Exceeding the budget alone does not imply
breakdown.

One can also plan ahead.
If $3\sum_i W_{-1}(d_i)<G(a)$, **every** prescribed finite sequence
of nonnegative coast lengths and these kicks is feasible. Indeed $p_i\le1$,
so every constructed prefix, starting with the empty one, has positive
margin and can take the next coast. [The advance guarantee](../APulso/ScheduleBudget.lean) proves this by
induction, including zero-length coasts and consecutive kicks.

## When a forced path is given

Write $B(u,w)=-\Pi[(u\cdot\nabla)w]$ with Leray projection $\Pi$.
For $H\ge0$, suppose $v$ takes state values on $[0,H]$, is continuous in $H^3$ and
satisfies $v'=\Delta v+B(v,v)+f$ in every signed Fourier row by right
derivatives on $[0,H)$. Use the projected force $f$. A continuous
nonnegative $r$ must bound every finite partial sum for $W_{-1}(f)$
there, including frequencies absent from $v$. Set
$A(t)=\int_0^t W_0(v(x))^2\,dx$, $p(t)=e^{-A(t)}$, $Q(t)=p(t)G(v(t))$.

For $0\le s\le t\le H$, apply [`observable_residual`](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/LifetimeComparisonLaw.lean#L65)
to the translated path starting at $v(s)$. The initial discrepancy vanishes. Multiplying
by $p(s)$ converts the local discount $p(x)/p(s)$ back to $p(x)$.
This proves the checked `ForcedOn.increment` inequality

$$
|Q(t)-Q(s)|\le 3\int_s^t p(x)r(x)\,dx.
$$

Summing over a partition bounds total variation by the same integral.
Thus $Q$ is absolutely continuous and $|Q'|\le 3pr$ almost everywhere.
Since $p>0$ and $p'=-W_0(v)^2p$, the switch-off value $g(t)=Q(t)/p(t)=G(v(t))$
is also absolutely continuous and satisfies

$$
|g'(t)-W_0(v(t))^2g(t)|\le 3r(t)\qquad\text{almost everywhere}.
$$

This consequence of the checked estimate uses only scalar derivatives
in time. It requires no derivative of $G$ on the state space.

`ForcedOn.switchOff` checks the preceding tail bound with $a=v(0)$, $b=v(t)$ and
$C=3\int_0^t pr$. Both theorems assume the forced path through the
chosen clock. The [stationary shear](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/README.md) shows why
the distinction matters. Under continued forcing $p(t)\to0$ while
every switch-off value remains $e^{-1/2}$.

## Constructing the forced path

For one projected $f\in C([0,H];\dot H^5)$ taking state values, suppose
$G(a)-3\int_0^H W_{-1}(f)>0$. The [local restart and continuation
argument](background.md#why-the-replay-exists) now gives existence and
uniqueness through $H$ in Lean. A [separate estimate](background.md)
gives nearby replays even outside that budget.

Integrate $f$ over each cell and kick by that increment at the right
endpoint. The [mesh argument](cells.md)
proves on paper that the histories converge in the uniform $\dot H^3$
norm with error at most a constant times the mesh size. It recovers
$\dot H^5$ states and identifies the equation, action and price.
Its constants depend on the **fixed** input.

There is also a [comparison using cumulative impulses](stability.md).
Let $X$ be the space with norm $W_{-1}$. With a common strict margin
and bounded total variation of the inputs in $X$, uniform convergence
of their primitives in $X$ suffices for uniform convergence of $A$, $G$
and $Q$ to those of a supplied path.
Identifying the limiting intervention price requires a separate argument.

## When action concentrates

A weak limit of the force can lose information even under a strict
margin. [Three kicks](action-loop.md) can return both velocity and net
impulse to zero after arbitrarily little time while leaving action
$1/192$. [Two opposite kicks](dipole.md) change the limiting $Q$ in
the stationary shear experiment. All force tests in those examples
are specified in the linked calculations.

Suppose the measures $W_0(u_n)^2\,dt$ on $[0,H]$ converge weakly to a
finite measure $\lambda$, and the velocities converge row by row almost
everywhere to $u$. Fatou's lemma on the rows and then against nonnegative
continuous time tests gives $\lambda\ge W_0(u)^2\,dt$. If the endpoints
also converge in $X$ to a state $b$, then

$$
\lim_n Q_n(H)=e^{-\lambda([0,H])}G(b)
\le e^{-\int_0^H W_0(u)^2\,dt}G(b).
$$

The action missing from the limiting path can only lower the discounted
reading at that same endpoint. At interior times with atoms, specify
how the observation time approaches the concentration.

## Next question

What changes of velocity can a burst produce for a given amount of
concentrated action? [Two choices of relative phase](phase.md) leave
the same action atom and different low modes. Begin by integrating the
equation in a fixed low Fourier row across the burst. The explicit
kicks cancel there. Compare the integrated nonlinear term with
Toromi's bound $W_{-1}(B(w,w))\le W_0(w)^2/2$. How close can the
surviving impulse come to that bound under the reality and divergence
constraints?
