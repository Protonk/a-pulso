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
margin and can take the next coast. This induction is a paper corollary.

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
chosen clock. The [stationary shear](../examples/README.md) shows why
the distinction matters. Under continued forcing $p(t)\to0$ while
every switch-off value remains $e^{-1/2}$.

## Constructing the forced path

Start with continuous $H^5$ forcing $f$ taking state values and
$m_0=G(a)-3\int_0^H W_{-1}(f)>0$. For each partition $\pi$ of $[0,H]$,
form $u_\pi$ by coasting on each cell and kicking at the right endpoint by
$d_i=\int_{t_{i-1}}^{t_i} f$. For the unit shear this gives amplitude
$h$ on a cell of length $h$, while the example uses $1-e^{-h}$ for exact
restoration. Since $\sum_i W_{-1}(d_i)\le\int_0^H W_{-1}(f)$, every coast
is feasible and $A\le-\log m_0$ uniformly in the mesh.

Write $\|\cdot\|_j$ for the homogeneous $H^j$ norm. By Toromi's
[`GlobalControl.transport_derivative`](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/GlobalControlTransport.lean#L78)
and [`h3_paid`](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/GlobalControlComparison.lean#L42), a coast of action
$J$ grows the norm $\|\cdot\|_3$ by at most $e^{32J}$. Iterating with
the kick triangle inequality gives the paper estimate

$$
\sup_t\|u_\pi(t)\|_3\le m_0^{-32}
\left(\|a\|_3+\int_0^H\|f(t)\|_3\,dt\right).
$$

The first target is a mesh-independent stability estimate. Take the
post-kick value at each node and correct $u_\pi$ by the undelivered
impulse $R_\pi(t)=\int_0^t f-\sum_{t_i\le t} d_i$. Then
$z_\pi=u_\pi+R_\pi$ is continuous in $H^3$ and
$\sup_t\|R_\pi(t)\|_5\le |\pi|\sup_t\|f(t)\|_5$, with $|\pi|$ the
largest cell length. Between nodes the defect in the forced equation is

$$
-\Delta R_\pi+B(u_\pi,u_\pi)-B(z_\pi,z_\pi).
$$

Use Toromi's [`MildState.product_bound`](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/MildState.lean#L145)
from $H^3\times H^3$ to $H^2$
to bound this defect by a constant times $|\pi|$. In the $H^3$ energy
estimate for the difference, absorb the $H^2$ error terms using the
$H^4$ dissipation. The goal is a constant $K$ independent of both meshes with

$$
\sup_{0\le t\le H}\|z_\pi(t)-z_\sigma(t)\|_3\le K(|\pi|+|\sigma|).
$$

Uniform $H^3$ convergence would give convergence of $W_0$ and hence of
$p$. The cell averages of $f$ converge uniformly, so the kick prices
would tend to $3\int_0^H p W_{-1}(f)$. Beyond stability, we still need
to identify the forced equation in the limit and recover $H^5$ values,
for example by heat smoothing, before applying $G$.
