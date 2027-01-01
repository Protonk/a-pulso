# Returning to rest can cost action

Start from rest, pulse a shear, then return exactly to rest. Can shrinking
the time occupied by the experiment erase its effect on $Q$? At every
frequency below, the velocity and the net impulse both finish at zero.
The undiscounted price is $3/4$, leaving margin at least $1/4$ from
$G(0)=1$. Yet $Q$ finishes at $e^{-1/192}$.

In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/action_loop.py`. The
[script](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/action_loop.py) uses fractions for the scaled
amplitudes, action and raw price. Times, exponentials and discounted
prices use floating point.

## Two coasts and three kicks

For an integer $N\ge1$ and a scalar $r$, use the velocity
$b_N(r)(x)=(0,Nr\cos(Nx_1),0)$.
Advection vanishes. The two signed rows give
$W_{-1}(b_N(r))=|r|$ and $W_0(b_N(r))=N|r|$. An unforced coast of
duration $t$ multiplies $r$ by $e^{-N^2 t}$ and adds action equal to
half the drop in $r^2$. Thus $G(b_N(r))=e^{-r^2/2}$.

To design the kicks, let $q$ be the heat multiplier across each gap.
Zero impulse and return to rest ask for
$d_1+d_2+d_3=q^2d_1+qd_2+d_3=0$.
Use $(d_1,d_2,d_3)=r(1,-(1+q),q)$. Choosing $q=1/2$ and $r=1/12$
keeps all amplitudes and action increments rational.

Take $\tau_N=\log(2)/N^2$. Use the interval $[0,4]$ and apply kicks
$b_N(d)$ at the following times, coasting everywhere else.

| Time | Incoming amplitude | Kick $d$ | Outgoing amplitude |
| --- | ---: | ---: | ---: |
| $1+\tau_N$ | $0$ | $1/12$ | $1/12$ |
| $1+2\tau_N$ | $1/24$ | $-1/8$ | $-1/12$ |
| $1+3\tau_N$ | $-1/24$ | $1/24$ | $0$ |

Each active coast halves the amplitude and contributes $1/384$ to the
action. The increments sum to zero, with $3\sum|d|=3/4$.
For a control, apply the very same ordered kicks at one clock. This leaves
$A=0$ and $Q=1$ because there is no time for dissipation between kicks.
The control still pays for all three interventions under the history
convention. It has the same final $G=1$ as the separated kicks.

[`Modes.turn`](../APulso/Return.lean) realizes both coasts and all three
kicks. [`Example.loop`](../APulso/LateKick.lean) selects the first
coordinate axis and checks the
active history at every $N$ and `Example.short_loop` proves that its
duration can be arbitrarily small with the same final $Q$. Padding with
rest and the following limit arguments are paper deductions.

For clients that imported `ActionLoop`, use `import APulso.LateKick`
for both corollaries. Import `APulso.Shear` for `wave`, `wave_observable`,
`wave_size`, `wave_live` and `wave_flow` in the `APulso.Shear` namespace.

Repeating this loop with independently chosen signs gives a
[sharp memory bound for questions about earlier kicks](causal-archaeology.md).

## Which data converge?

Write $X$ for the mean-zero Fourier space with norm $W_{-1}$.
Let $\mu_N=\sum_i b_N(d_i)\delta_{t_i}$ be the vector measure of the
separated kicks. For every continuous scalar time test $\varphi$,

$$
\left\|\int\varphi\,d\mu_N\right\|_X
=\left\|\sum_i(\varphi(t_i)-\varphi(1)) b_N(d_i)\right\|_X
\le \tfrac14\,\omega_\varphi(3\tau_N)\longrightarrow0,
$$

where $\omega_\varphi$ is the modulus of continuity. The same estimate
holds for pairings with norm-continuous $X^*$-valued time tests. The
control's signed measure vanishes identically. Total variation of the
separated measure remains $1/4$.

The cumulative impulse has $X$-norm $1/12$ and $1/24$ on the two
successive gaps, hence $L^1_t X$ norm $\tau_N/8$. Both the primitive and
the post-kick velocity tend to zero in $L^p_t X$ for every finite $p\ge1$,
but their suprema stay at $1/12$. At any fixed time, even at $t=1$,
the velocity is eventually exactly zero. Its $L^q_t W_0$ norm tends
to zero for $1\le q<2$ by the height $O(N)$ and duration $O(N^{-2})$.
At the exponent two,

$$
W_0(u_N(t))^2\,dt \ \rightharpoonup\ \tfrac1{192}\,\delta_1.
$$

Indeed this positive measure has fixed mass supported on a shrinking
interval. Evaluating the limiting velocity alone gives zero action.
At $t=1$ the histories have yet to spend any of the concentrated action.
Convergence of measures alone gives no choice of reading at an atom.

## What to retain

At one terminal time, retain the action alongside the state. If $b_n\to b$
in $X$ with $b$ a state, Toromi gives $G(b_n)\to G(b)$. For a prescribed
finite $A$ and $G(b)>0$,

$$
e^{-A_n}G(b_n)\to e^{-A}G(b)
\quad\Longleftrightarrow\quad A_n\to A.
$$

Divide by $G(b_n)$ eventually and take logarithms for the reverse direction.
[`History.tendsto_iff_action`](../APulso/Limits.lean) checks this equivalence.
When $G(b)=0$ the readings go to zero regardless of nonnegative $A_n$.
This is `History.tendsto_of_zero`.

If $A_n\to A$ and the prices $C_n\to C$, `History.limit_bound` gives
$|e^{-A}G(b)-G(a)|\le C$. Replacing $C$ by the price of the limiting
force here would give a false inequality. The zero force costs zero and
the loop loses $1-e^{-1/192}>0$.

Across an interval, one can track the positive action measures, or prove
enough convergence to identify their limit with the action of the limiting
velocity. For instance, strong $L^2_t W_0$ convergence suffices by
Cauchy–Schwarz applied to the difference of squares. A [fixed continuous
force](cells.md) with the stated Sobolev bound and strict margin gives
stronger control. The kicks above have unbounded $\dot H^5$ norms as
$N$ increases. They cannot be cell integrals of that one force.
