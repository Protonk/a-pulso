# Opposite kicks can leave a low mode

The [shear loop](action-loop.md) hides action while leaving the velocity
unchanged. Does keeping the concentrated action tell us which state
emerges from a short burst? Here are two inputs with the same limiting
force, the same size in each forced row and the same action atom. The
output depends on a relative sign.

The [terminal experiment](terminal.md) uses a related interaction to
test a hidden direction. It gives a Lean-checked residual bound for
that experiment. [Rotating a forced excursion](nine.md) uses the same
transport geometry and controls the entire family of coupled rows in
Lean. The asymptotic calculation below remains on paper.

## An exact reduction

Start at $u=(0,0,B\sin y)$ with $B=1/2$. Fix $\alpha=\gamma=1/16$
and choose $\sigma=+1$ or $-1$. At time zero kick by

$$
d_N=(0,\alpha N\cos(Nx),\ \sigma\gamma N\cos(Nx+y))
$$

and at time $1/N^2$ kick by $-d_N$. Both fields are smooth, mean zero
and divergence free. The raw price is
$6(\alpha+\gamma N/\sqrt{N^2+1})\le3/4<G(u)=e^{-1/8}$.
As in the [parallel shear experiment](dipole.md), integration against
each continuous scalar time test gives a vector tending to zero in
the space $X$ with norm $W_{-1}$. The primitive also tends to zero
in $L^p_t X$ for $1\le p<\infty$.

Use fast time $\tau=N^2t$ and set
$s(\tau)=e^{-\tau}-\mathbf{1}_{\tau\ge1}e^{1-\tau}$. Write the velocity as

$$
(0,\ U(t)\cos(Nx),\ \theta(t,x,y)),\quad
U(t)=\alpha N s(\tau),\quad
\theta=\Re\left(e^{iy-t}\sum_{m\in\mathbb Z}a_m(\tau)e^{imNx}\right).
$$

The only advective term is $U\cos(Nx)\partial_y\theta$ in the vertical
component. It has zero divergence, so the pressure gradient vanishes.
Removing the slow heat factor $e^{-t}$ gives, between kicks,

$$
a_m'=-m^2a_m-\frac{i\alpha}{2N}s(\tau)(a_{m-1}+a_{m+1}).
$$

Initially $a_0=-iB$ and all other rows vanish. The kicks add
$\sigma\gamma N$ and $-\sigma\gamma N e^{1/N^2}$ to $a_1$.
For each fixed $N$, the diagonal heat flow is contractive on $\ell^1$
with any weight $(1+|m|)^j$, $j\ge0$. The shifts are bounded there.
Iteration of the integral equation converges on finite intervals by the
exponential series, giving smooth spatial fields and the row equation
on each coast. Strong uniqueness identifies these fields with the
unforced coasts. There is no Fourier cutoff in this argument.

## The surviving mode

Let $c=\int_0^\infty s^2=1-e^{-1}$, with $\int_0^\infty |s|=2c$.
The integral equation and Grönwall give $\sup_\tau\|a\|_1=O(N)$,
where this subscript denotes the sequence $\ell^1$ norm. Indeed the two
jumps have size $O(N)$ and the coupling has norm at most $\alpha|s|/N$.
Subtract the principal heat response, writing
$r=a-\sigma\gamma N s\,\mathbf e_1$ with $\mathbf e_1$ the unit sequence
at index one. The remaining jump at $\tau=1$ has size $O(1/N)$.
The coupling applied to $a$ has size $O(|s|)$, so
$\sup_\tau\|r\|_1=O(1)$. Integrating the equation at $m=0$ now gives,
uniformly in $\tau$,

$$
a_0(\tau)=-i\left(B+\sigma\frac{\alpha\gamma}{2}
\int_0^\tau s(v)^2\,dv\right)+O(1/N).
$$

Take $T_N=2\log N$, $t_N=T_N/N^2$. At $t_N$ the $m\ne0$ rows have
total $X$ norm $O(1/N)$ by the bound on $r$ and $|s(T_N)|=O(N^{-2})$.
The in-plane shear also vanishes in $X$. Thus the state tends in $X$ to
$(0,0,b_\sigma\sin y)$ where $b_\sigma=B+\sigma\alpha\gamma c/2$.
At every fixed $H>0$ the corresponding limit has amplitude
$e^{-H}b_\sigma$, by the same estimates.

## How much action is concentrated?

Counting both signs of every row gives $W_0=|U|+e^{-t}\sum_m|a_m|$.
On $[0,T_N]$ we have $W_0/N=(\alpha+\gamma)|s|+O(1/N)$, since
$\tau |s(\tau)|$ is bounded. Hence

$$
\int_0^{t_N} W_0^2\,dt=\int_0^{T_N}(W_0/N)^2\,d\tau
\longrightarrow D=(\alpha+\gamma)^2c.
$$

For $\tau\ge T_N$ the nonzero $m$ part of $r$ is
$O((1+\tau)e^{-\tau})$ in $\ell^1$, by convolving the $O(|s|)$ source
with $e^{-\tau}$ and allowing for the remaining jump. Thus on $[t_N,H]$
the Wiener norm approaches $e^{-t}|b_\sigma|$ uniformly. The limiting
action measure on $[0,H]$ is $D\delta_0+b_\sigma^2e^{-2t}\,dt$.
Only its atom is common to the two signs.

There are no further kicks after $t_N$ for large $N$. By restart and
Toromi's Lipschitz estimate at $t_N$,

$$
Q_N(H)=Q_N(t_N)\longrightarrow \exp(-D-b_\sigma^2/2).
$$

The two limits are approximately $0.87328357$ and $0.87436240$.
For these parameters the surviving change $|b_\sigma-B|$ is $D/8$.
The [endpoint criterion](action-loop.md#what-to-retain) takes the
limiting state as input. This experiment shows why a theory of rough
forcing must also explain how that state is selected.

In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/phase.py`. The [script](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/phase.py)
checks the predicted $b_\sigma$ and $D$ numerically with a finite band
and fourth-order Runge–Kutta. Each coast uses its own endpoint values
at the jump. At $N=64$ it separately halves the time step and enlarges
the band for both signs. This is a diagnostic for the paper calculation.
