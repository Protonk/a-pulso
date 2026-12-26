# Comparing cumulative impulses

Here is one sufficient condition for the **readings** to converge. It
compares two inputs directly, using the ability to switch both off at
the same clock. It also explains the importance of the word *uniform*.
The [short loop](action-loop.md) has a primitive tending to zero in every
finite $L^p$ and a fixed error in $Q$.

## Statement

Start at the same state $a$ on $[0,H]$. Each evolution is either a finite
history or a supplied regular path as in the [opening note](switch-off.md)
with continuous projected force in $X$, the space with norm $W_{-1}$.
Denote the force measures by $\mu,\nu$ (kicks or densities). Read after
all kicks at a clock, including at zero. Assume a common margin $m>0$
at every prefix, meaning each discounted price through that clock is
at most $G(a)-m$. Put $K=-\log m$ and

$$
\varepsilon=\sup_{0\le t\le H}\|(\mu-\nu)([0,t])\|_X,\qquad
V=|\mu-\nu|_X([0,H]),
$$

where $V$ is total variation in $X$. Then for each $T\in[0,H]$,

$$
\max\big\lbrace |A_u(T)-A_v(T)|,\ |G(u(T))-G(v(T))|,\ |Q_u(T)-Q_v(T)|\big\rbrace
\le 2\sqrt K\,(1+e^{2K})\sqrt{8\varepsilon V}.
$$

In particular, uniform convergence of cumulative impulses with bounded
variation and a common strict margin suffices. The price itself need
not converge. Opposite kicks at a common clock can raise the price
while preserving the entire cumulative input and all post-kick readings.

## Paper proof

Switch both inputs off just after $T$. Continue to denote the two
velocities by $u,v$. The [tail bound](switch-off.md#what-a-kick-can-change)
and its regular-path version give global continuations, each with
total action on $[0,\infty)$ at most $K$. Restrict the difference
$\eta=\mu-\nu$ to $[0,T]$, and put $F(t)=\eta([0,t])$, constant after $T$.
Its sup norm is at most $\varepsilon$ and its variation including the
initial jump is at most $V$.

**The linear response.** Write $Z(t)=\int_{[0,t]}e^{(t-s)\Delta}\,d\eta(s)$.
Integrating the heat kernel in time in each row gives
$\int_0^\infty W_1(Z)\le V$, since a row of frequency $k$ picks up
the factor $|k|/|k|^2$. Integration by parts gives

$$
Z_k(t)=F_k(t)-\int_0^t |k|^2 e^{-(t-s)|k|^2} F_k(s)\,ds.
$$

For the projection to $0<|k|\le R$ it follows that

$$
W_0(P_{\le R}Z(t))\le\varepsilon\left(R+
\int_0^\infty\sup_{0<r\le R} r^3 e^{-sr^2}\,ds\right)
\le4R\varepsilon .
$$

Indeed the integrand is bounded by $\min(R^3,s^{-3/2})$.
In the square of $W_0(Z)$ order each pair by its larger frequency.
Thus $W_0(Z)^2\le 2\sum_k |Z_k|W_0(P_{\le |k|}Z)\le8\varepsilon W_1(Z)$.
Write $\delta=\|W_0(Z)\|_{L^2(0,\infty)}\le\sqrt{8\varepsilon V}$.

**The nonlinear difference.** Set $y=W_0(u-v)$, $b=(W_0(u)+W_0(v))/2$,
$D(t)^2=\int_0^t y^2$ and $L(t)=\int_0^t by$. Then $\int_0^\infty b^2\le K$.
[Toromi's paired estimate, §2](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/paper/lifetime-observable.rst)
applied to $(u+v)/2$ and $u-v$ gives
$W_{-1}(B(u,u)-B(v,v))\le by$.
By summing the rowwise $L^2$ heat norms,

$$
\|W_0(e^{s\Delta}g)\|_{L^2(0,\infty;\,ds)}\le W_{-1}(g)/\sqrt2.
$$

The difference equation in each row has linear response $Z$ plus the
heat convolution of the nonlinear difference. Minkowski therefore gives
$D(t)\le\delta+L(t)/\sqrt2$, hence $D(t)^2\le2\delta^2+L(t)^2$.
Use $(L^2)'=2Lby\le y^2/2+2b^2L^2$ and integrate to obtain

$$
L(t)^2\le2\delta^2+4\int_0^t b^2 L^2,\qquad
D(\infty)\le(1+e^{2K})\delta
$$

by Grönwall. The action difference on any subinterval is bounded by
$2\int_0^\infty by\le2\sqrt K D(\infty)$. Apply this to the prefix, the
tail and the whole half-line. The latter two actions give $G$ and $Q$
respectively by exponentiating their negatives, a 1-Lipschitz operation
on nonnegative actions. The estimate is independent of the chosen $T$.
