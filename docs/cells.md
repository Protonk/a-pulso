# Kicks from a fixed force

The [short shear loop](action-loop.md) concentrates action on finer and
finer time scales. Does this still happen when every subdivision integrates
**the same force**? Here is a paper proof for the continuous inputs of the
[opening note](switch-off.md), using its notation for $B$, $W_j$ and $G$.
Lean now [constructs the path](background.md#why-the-replay-exists)
by local restart and continuation. The direct construction below also
aims at a uniform rate in $\dot H^3$ and convergence of the price.
Those stronger convergence claims remain on paper.

The [checked mesh comparison](continuous.md) proves convergence
of the terminal field in $W_{-1}$, action and switch-off readings,
including after an extra kick inside a cell under the corresponding
budget. [Mesh.realize_mass](../APulso/MeshBudget.lean) proves
attainment of all partitions under the budget below.

## Claim

Fix a state $a$, a finite horizon $H>0$ and a projected force
$f\in C([0,H];\dot H^5)$ taking state values. Write $\|\cdot\|_j$ for
the homogeneous Sobolev norm of order $j$. Assume

$$
m=G(a)-3\int_0^H W_{-1}(f(t))\,dt>0.
$$

For any partition $\pi$, coast on each cell and add
$d_i=\int_{t_{i-1}}^{t_i}f(s)\,ds$ at its right endpoint, including $H$.
Let $u_\pi$ take post-kick values at nodes, and let $h_\pi$ be the maximum
cell length. As $h_\pi\to0$, these histories converge uniformly in
$\dot H^3$ to a forced path with the regularity and row equation of
`ForcedOn`. The error is $O(h_\pi)$ in that norm. The action, discounted
switch-off value and discounted price converge on the whole interval.

## A bound common to all partitions

The increments are states and $\sum_i W_{-1}(d_i)\le\int_0^H W_{-1}(f(t))\,dt$.
Every prefix therefore retains margin at least $m$. The [finite-history
argument](switch-off.md#what-a-kick-can-change) gives existence of all
coasts by induction and $A_\pi(t)\le-\log m$, including inside each coast.

On a coast of action $J$, Toromi's
[`transport_derivative`](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/GlobalControlTransport.lean#L78)
and [`h3_paid`](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/GlobalControlComparison.lean#L42)
bound growth of the **squared** $\dot H^3$ norm by the factor $e^{64J}$.
Taking square roots and applying the triangle inequality at kicks gives

$$
\|u_\pi(t)\|_3\le M:=m^{-32}
 \left(\|a\|_3+\int_0^H\|f(t)\|_3\,dt\right).
$$

[Mesh.h3_paid](../APulso/PaidMesh.lean) verifies the estimate at
mesh nodes with $H\sup\|f\|_3$ in place of the integral. This form
suffices for [Arc.h3_paid](../APulso/H3Limit.lean).

## Compare two meshes

Correct the undelivered impulse inside each cell. Put

$$
R_\pi(t)=\int_0^t f(s)\,ds-\sum_{t_i\le t}d_i,
\qquad z_\pi=u_\pi+R_\pi.
$$

The jumps cancel, so $z_\pi$ is continuous in $\dot H^3$.
With $F=\sup_t\|f(t)\|_5$ we have $\|R_\pi\|_5\le Fh_\pi$ and
$\|z_\pi\|_3\le L:=M+FH$. On each cell the right derivative satisfies

$$
z_\pi'=\Delta z_\pi+B(z_\pi,z_\pi)+f+e_\pi,\qquad
e_\pi=-\Delta R_\pi+B(u_\pi,u_\pi)-B(z_\pi,z_\pi).
$$

Use Toromi's [`MildState.product_bound`](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/MildState.lean#L145),
$\|B(x,y)\|_2\le64\|x\|_3\|y\|_3$. Expanding the difference in its two
slots gives $\|e_\pi\|_2\le D h_\pi$ with $D=(1+64(M+L))F$.

On the common refinement put $w=z_\pi-z_\sigma$, $E=\|w\|_3^2$ and
$Y=\|w\|_4$. Pair the difference equation with $w$ in $\dot H^3$.
Moving one Fourier power to $w$ bounds any forcing term $g$ in this
pairing by $Y\|g\|_2$. With $b=D(h_\pi+h_\sigma)$ this gives

$$
\tfrac12 E'_+\le-Y^2+Y(128L\sqrt E+b),
\qquad E'_+\le (128L)^2E+b^2.
$$

The second inequality follows by completing the square. Each path has
a right $\dot H^3$ derivative along the coast and at the start of the
next cell. The scalar comparison therefore applies cell by cell, with
continuous $E$ at joins. Starting from $E(0)=0$ gives

$$
\sup_t\|z_\pi(t)-z_\sigma(t)\|_3
\le \sqrt H\,e^{(128L)^2H/2}D(h_\pi+h_\sigma).
$$

Completeness gives a common continuous limit $v$. Letting $h_\sigma$
go to zero and subtracting $R_\pi$ proves the asserted rate for $u_\pi$.

## Recover the state and the observations

In each signed row integrate the equation for $z_\pi$ over the cells.
The uniform $\dot H^3$ limit passes through the Laplacian in $\dot H^1$
and through $B$ in $\dot H^2$. The error tends uniformly to zero there.
Thus $v(0)=a$ and $v'=\Delta v+B(v,v)+f$ row by row, with continuous
right hand side. Reality, zero mean and transversality pass to the limit.

We still need $\dot H^5$ values to apply $G$. For $s\ge3$,

$$
\|B(v,v)\|_{s-1}\le 2^s W_0(v)\|v\|_s.
$$

Indeed the derivative can use the output frequency by transversality.
Projection is contractive. Split $|p+q|^s$ between the two inputs with
factor $2^{s-1}$ and use the $\ell^1*\ell^2$ convolution bound twice.
The row equation gives

$$
v(t)=e^{t\Delta}a+\int_0^t e^{(t-r)\Delta}\big(B(v(r),v(r))+f(r)\big)\,dr.
$$

The heat multiplier from
$\dot H^{s-1}$ to $\dot H^{s+1/2}$ has norm at most
$C\,t^{-3/4}$ by maximizing $|k|^{3/2}e^{-t|k|^2}$. This is integrable
at zero. The initial field and force terms are bounded in $\dot H^5$
by heat contraction. Hence a uniform bound at $s$ gives one at $s+1/2$
for $s=3,7/2,4,9/2$. One can take the norm on finite output sets first
and then exhaust the lattice. This supplies the required state at every
time, including $H$.

Both $W_0$ and $W_{-1}$ are controlled by $\|\cdot\|_3$ by Cauchy–Schwarz
on the signed lattice. Uniform convergence in $\dot H^3$ gives uniform
convergence of the integrated action and discount. Toromi's Lipschitz
bound gives the same for $G$ and thus $Q$. Finally the cell averages of
$f$ converge uniformly to $f$ by uniform continuity. The discounted
kick price is the corresponding right-endpoint sum with the cell
average inside $W_{-1}$. It converges to $3\int_0^t p(s)W_{-1}(f(s))\,ds$
uniformly in $t$, since one unfinished cell costs at most
$3h_\pi\sup_s W_{-1}(f(s))$.
