# What does one clock integrate?

This is a calculation for the [one-clock problem](one-clock.md).
The Lean proofs use the forward recursion. The backward formula,
the exact examples and the compact moment representation below are
companion calculations outside Lean.

## Starting at the observed row

Let $L=H-s$, $x=H-t$, and $p(t)=e^{-(t-s)}$. Strip the common unit
of heat damping off every row. Start at the readout row 1 and
propagate **backwards** through $k$ transfers,

$$
\begin{aligned}
K_{0,m}(x)&=\mathbf 1_{m=1}e^{-m^2 x},\\
K_{k+1,m}(x)&=\frac12\int_0^x e^{-m^2(x-y)}e^y
  (K_{k,m-1}(y)+K_{k,m+1}(y))\,dy,\\
F_k(x)&=K_{k,1}(x)+K_{k,-1}(x).
\end{aligned}
$$

Then the coefficient in the forward calculation is

$$
L^a_{k,1}(H)=\frac{e^{-(k+1)L}}4\int_0^L a(H-x)F_k(x)\,dx.
$$

To see this, expand the forward recursion into ordered times
$t<t_1<\cdots<t_k<H$. Unit heat damping contributes $e^{-(H-t)}$,
which combines with $p(t)$ at the source to give $e^{-L}$. Each
transfer contributes $p(t_i)=e^{-L}e^{H-t_i}$ and a factor $1/2$.
The remaining heat depends on the square of the row on each time
interval. Sum from the last transfer back to the first. Either
source row is allowed. At $k=0$ this gives
$e^{-L}e^{-x}/4$ as the kernel, agreeing with the direct test.
Every fixed calculation uses a finite sum of integrals on a compact
simplex.

The odd kernels vanish. For even $k$, all derivatives below $k$
vanish at zero and

$$
F_k^{(k)}(0)=2^{-k}\binom{k+1}{k/2}.
$$

The simplex has volume $x^k/k!$. At zero lag each exponential tends
to one, and the binomial counts paths of length $k$ from either
source row to 1. This gives a second way to see why the orders
are independent. The [Lean proof](../APulso/IndependentOrders.lean)
works directly with bounded pulses.

## Make the first three coefficients vanish exactly

In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/one_clock.py`. The
[script](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/one_clock.py) represents functions as finite
rational sums of $x^j e^{rx}$ with integer $r$. Integrating a monomial
with $r\ne0$ takes repeated integration by parts. When $r=0$ it
raises the degree. Keeping this case matters.

Choose the first $n$ even kernels $F_0,\ldots,F_{2n-2}$. For each
exponent $r$ present take one more than its largest polynomial degree
as the multiplicity of a root of a monic polynomial $P$. Put
$D=d/dx$. Then $P(D)$ annihilates all chosen kernels. Set

$$
g=P(D)F_{2n},\quad d=\deg P+2,\qquad
a(H-x)=P(-D)\big[(x(L-x))^d g(x)\big].
$$

Use zero outside the interval. The profile and its derivative vanish
at both joins. Moving $P(-D)$ across the integral leaves no boundary
terms. Each chosen coefficient vanishes and the next integral is

$$
\int_0^L (x(L-x))^d g(x)^2\,dx.
$$

For $n=1,2,3$ the script checks $g\ne0$ by collecting like exponential
monomials. A [single walk](oeis.md#can-the-next-kernel-disappear-with-all-the-earlier-ones)
gives $g\ne0$ for every $n\ge1$.
Distinct real exponents with polynomial coefficients are
independent, as is seen by taking the largest exponential at positive
infinity. Analyticity then gives strict positivity of the integral.
The script also checks the integrated identities symbolically and
verifies the leading path counts. For $L=1/2$ it gives the following
signed coefficients of $T$ for **three different profiles**.

| Powers erased | First surviving power | Approximate coefficient |
| --- | ---: | ---: |
| 1 | 3 | $-1.65544\,10^{-7}$ |
| 1, 3 | 5 | $+1.16944\,10^{-9}$ |
| 1, 3, 5 | 7 | $-1.07128\,10^{-10}$ |

Only the displayed sizes use decimal approximations. Scaling a profile
scales the whole record. These are cancellations of Taylor coefficients.
For cancellation at prescribed nonzero amplitudes see the
[finite-menu theorem](one-clock.md#every-finite-menu-can-miss).

## A factorization to investigate

The terminal experiment can be described by a single bounded
**signed** functional on a compact interval. Here is an elementary
construction using finite random walks. It gives a precise test for
what information such a factorization might discard.

Put $C(t,H)=\int_t^H p(u)\,du$, $R=C(s,H)$. For each source time $t$,
divide $[t,H]$ into $N$ equal cells of length $\Delta$, and let
$Y_0$ be uniform on the circle. Add independent equiprobable steps
$\pm\sqrt{2\Delta}$ to get $Y_1,\ldots,Y_N$ modulo $2\pi$. Define

$$
Z_N=\sum_{i=0}^{N-1}\cos(Y_i)\int_{\text{cell }i}p(u)\,du,\qquad
\Lambda_{a,N}(\phi)=\frac{e^{-L}}{4}\int_s^H a(t)
  \mathbb E[2\cos(Y_0)\cos(Y_N)\phi(Z_N)]\,dt .
$$

Since $|Z_N|\le C(t,H)$, the functionals on $C([-R,R])$ have norm
at most $e^{-L}\int_s^H |a|/2$. Adding $\pi$ to every angle proves
evenness. The two endpoint cosines explain why a positive probability
law for $Z_N$ alone would be the wrong object.

For each fixed $k$, expanding $Z_N^k/k!$ gives the integral over
ordered transfer times of the product of the $k$ cell cosines with
their factors $p(u)$. On Fourier mode $m$, a step of the walk has
multiplier $\cos(m\sqrt{2\Delta})$. Over $\ell$ steps it has multiplier

$$
\cos(m\sqrt{2\Delta})^\ell
\longrightarrow e^{-m^2 v}\quad\text{when }\ell\Delta\to v,
$$

by the expansion at zero. Multiplying by a cosine transfers half the
coefficient to each neighbor. Start from the terminal cosine, propagate
back to the first angle and integrate against $2\cos(Y_0)$. The two
terminal signs contribute equally by reflection. Thus the limit
starts at row 1 and sums the two source rows, exactly as above.
There are finitely many modes at fixed $k$. Bounded convergence on
the time simplex, including the source time, gives

$$
\lim_{N\to\infty}\Lambda_{a,N}(z^k)= k!\,L^a_{k,1}(H).
$$

Uniform polynomial approximation and the common norm bound now give a
limit $\Lambda_a$ on every continuous test. Its values on powers fix
it uniquely. Conversely its cosine transform gives the entire small
kick experiment by the uniformly convergent cosine series,

$$
T_a(H;\varepsilon)=\varepsilon\Lambda_a(z\mapsto\cos(\varepsilon z)).
$$

This separates two possible losses. Recovering $\Lambda_a$ from exact
readings accumulating at zero is unique. Whether $a\mapsto\Lambda_a$
itself has a kernel on $C^1$ is precisely what remains open.
A contribution born at $t$ can only affect $|z|\le C(t,H)$.
These intervals shrink strictly with $t$. Their nesting suggests
trying to recover the earliest part of the profile from tests near
the outer edge. Nesting alone supplies no lower bound against a
signed source oscillating at its onset. The [tent argument](one-clock.md#a-head-start-is-enough)
needs an actual time gap between a positive contribution and the first
possible opposing contribution.
