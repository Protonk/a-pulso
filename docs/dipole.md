# Two opposite kicks on a moving background

From the [lab checkout](../paper/README.md#older-calculations),
[run the experiment](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/dipole.py) with
`python3 -B examples/dipole.py`. The script evaluates exact heat
integrals in floating point, including the unforced tail after the last
kick. These are paper calculations for parallel shears.

## From rest

Add $(0,\beta N\cos(Nx),0)$ at time zero and subtract the same field
at $1/N^2$. Take $\beta=1/8$. The raw price is $6\beta=3/4<G(0)$.
The amplitude of the shear is $\beta N s(N^2t)$ with

$$
s(\tau)=e^{-\tau}-\mathbf{1}_{\tau\ge1}e^{1-\tau},
\qquad \int_0^\infty s^2=1-e^{-1}=:c,\quad \int_0^\infty|s|=2c.
$$

For every $H\ge1/N^2$, the action spent plus the unforced action
remaining equals $\beta^2c$. Therefore $Q(H)=e^{-\beta^2c}$ exactly.
At any fixed $H>0$ the velocity tends to zero in every fixed Sobolev
norm by exponential decay. The unforced reading $G$ tends to one.

Let $X$ be the Fourier space with norm $W_{-1}$. Testing the signed
kicks against a continuous scalar time function $\varphi$ gives
$X$ norm $\beta|\varphi(0)-\varphi(1/N^2)|\to0$. The primitive tends
to zero in every finite $L^p_t X$ for $p\ge1$, with supremum $\beta$.
The same cancellation works even against norm-continuous
$X^*$-valued time tests. In contrast, using a second kick of size
$-\beta N/e$ to cancel the **velocity** exactly would leave net impulse
of $X$ norm $\beta c$. The [three-kick loop](action-loop.md) achieves
both cancellations.

## Add the pair to the original experiment

Start at the [unit shear](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/README.md), with $N\ge8$
restorations on $[0,H]$, $H=1/8$. Add the same pair at frequency $N$,
now with $\beta=1/32$. The two shears are parallel, so there is no
advection. The raw price of all interventions is at most
$3H+6\beta=9/16<e^{-1/2}$.

With and without the pair the force measures converge, against the time
tests above, to $(0,\cos x,0)\,dt$ by the restoration Riemann sum.
Both terminal states converge in every fixed Sobolev norm to the unit
shear. The discount is more delicate. The Wiener norm adds the absolute
amplitudes, so its square has a cross term. Write $l_N(t)$ for the
low amplitude, continuing **without** restorations after $H$.
Then $0\le l_N\le1$ and

$$
\log\frac{Q_{\rm control}(H)}{Q_{\rm pair}(H)}
=\beta^2c+2\int_0^\infty l_N(t)\,\beta N |s(N^2t)|\,dt
\le\beta^2c+\frac{4\beta c}{N}.
$$

The limiting values are $e^{-5/8}$ and $e^{-5/8-\beta^2c}$.

The limiting prices also differ. At the second high kick the action
tends to $J=\beta^2(1-e^{-2})/2$. At restoration clocks away from zero
the extra action tends uniformly to $\beta^2c$. The restoration price
on $[0,\varepsilon]$ is at most $3\varepsilon$, so the two limits are

$$
C_{\rm control}\to 3(1-e^{-H}),\qquad
C_{\rm pair}\to 3\beta(1+e^{-J})+3e^{-\beta^2c}(1-e^{-H}).
$$

Allowing the modes to interact can also [change the emerging state](phase.md).
