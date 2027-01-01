# When the occupied rows move out through an annulus

For an actual motion the test in
[§1.42](../paper/A-PULSO.md#14217-how-much-of-the-hand-must-stay-together)
asks whether $\sqrt{T-t}\sum_p m_p(r,t)\to0$ at a fixed start $r$.
Can the energy balance, the separate row equations and the size
bound on the convolution alone force this rate?
An Opus 5.6 reader suggested the following test.
The energy gap is zero, yet the scaled sum of the four-sign
readings tends to a strictly positive number. We can make that
number as large as we like.

We prescribe an input $b_p$ to each row. It obeys the size
bound for the projected nonlinearity. We will check at the end
why these inputs cannot come from the motion. **The example
gives no singular solution of Navier–Stokes.**

## Move the annulus

Work on the $2\pi$-periodic three-torus with normalized volume.
Count every $p\in\mathbb Z^3$, including both signs. For each
pair $\pm p\ne0$ choose the same real unit vector $v_p=v_{-p}$
perpendicular to $p$. Set $u_0=0$ and $u_p=x_p v_p$ otherwise.
These are the Fourier coefficients of a real, mean-zero,
divergence-free velocity.

Take a nonnegative smooth radial function $\chi$ on $\mathbb R^3$
positive precisely on $a<|\xi|<b$, with $0<a<b$. Put $\phi=\chi^2$.
Dilate the annulus so that
$$
 F_0=\int_{\mathbb R^3}\phi
     =4\int_{\mathbb R^3}|\xi|^2\phi(\xi)\,d\xi>0 .
$$
This works since a dilation multiplies the ratio of second
moment to mass by the square of the scale.

Choose $T>0$ small and for $0\le t<T$ put
$$
 \rho=\sqrt{T-t},\qquad
 x_p(t)=\sqrt{\theta(\rho)}\,\rho^2\chi(\rho p),\qquad
 e_p=x_p^2 .
$$
Every closed prefix uses finitely many rows. Each fixed row
vanishes on a final interval. The positive factor $\theta$
will enforce the exact energy balance.

## Pay for heat

Write
$$
 F(\rho)=\rho^3\sum_p\phi(\rho p),\qquad
 J(\rho)=\rho^3\sum_p|\rho p|^2\phi(\rho p).
$$
The energy $E=\sum_p e_p$ is $\theta\rho F$ and
$Y=\sum_p |p|^2e_p$ is $\theta J/\rho$. A lattice Riemann sum
with mesh $\rho$ for a compactly supported Lipschitz function
has error $O(\rho)$. Compare each sample to the values on its
cube. Their difference is $O(\rho)$ and the cubes meeting the
support have bounded total volume. Hence
$$
 F=F_0+O(\rho),\qquad J=F_0/4+O(\rho),\qquad \rho F'=O(\rho).
$$
For the last estimate differentiate the locally finite sum.
The result for $\rho F'$ is the Riemann sum for
$\operatorname{div}(\xi\phi)$, whose integral is zero.

Take $T$ small enough that $F\ge F_0/2$. For any $\Theta>0$ set
$$
 \theta(\rho)=\Theta\frac{F_0}{F(\rho)}
   \exp\left(\int_0^\rho\frac{4J(z)/F(z)-1}{z}\,dz\right).
$$
The integrand is bounded. Thus $\theta\to\Theta$ and
$\theta'/\theta$ stays bounded independently of $\Theta$.
Since $\frac{d}{d\rho}(\theta\rho F)=4\theta J$ and
$d\rho/dt=-1/(2\rho)$, we obtain
$$
 E'(t)=-2Y(t),\qquad 2\int_t^T Y=E(t),\qquad
 \frac{E(t)}{\rho}\longrightarrow\Theta F_0,\qquad
 \rho Y(t)\longrightarrow \Theta F_0/4 .
$$
The heat payment is finite. Both the limiting energy and the
energy of the zero trace vanish, so their difference $D$ is zero.
For large $\Theta$ the lower bound $\rho Y\ge1/8192$ of (152)
holds near $T$. Even after deleting any fixed finite list,
the sum $\sum_p|p|^6e_p(t)$ in (94) has order $\rho^{-5}$,
since $|p|$ on the support lies between $a/\rho$ and $b/\rho$.

## Check the convolution bound

Use viscosity one and zero prescribed force. Define the input
and its work by
$$
 b_p=u'_p+|p|^2u_p,\qquad
 w_p=2\operatorname{Re}\langle u_p,b_p\rangle
     =e'_p+2|p|^2 e_p .
$$
These primes denote time derivatives. The energy balance gives
$\sum_p w_p=0$ at every date. We claim that for sufficiently
small $T$ and sufficiently large $\Theta$ we also have
$$
       |b_p|\le |p|\sum_q x_q x_{p-q}\le |p| E .
$$
The second inequality is Cauchy–Schwarz. For the first, put
$\xi=\rho p$. Differentiating $x_p$ gives, for $p\ne0$,
$$
 b_p=\sqrt\theta\,v_p
 \left[\left(|\xi|^2-1-\frac{\rho\theta'(\rho)}{4\theta}\right)
       \chi(\xi)-\tfrac12\xi\cdot\nabla\chi(\xi)\right].
$$
The bracket is bounded independently of $\Theta$ and vanishes
off the annulus. On $a\le|\xi|\le b$ the proposed upper bound is
$$
 \theta |\xi|\,\rho^3\sum_q\chi(\rho q)\chi(\xi-\rho q).
$$
The sum including $\rho^3$ approaches $(\chi*\chi)(\xi)$
uniformly by the same cube estimate. The supports and Lipschitz
constants in the integration variable are uniformly bounded.
This convolution has a positive minimum on the closed annulus.
Indeed choose $\max(a,b/2)<l<b$. Each such $\xi$ is the sum
of two vectors of length $l$, giving a positive integrand
on an open set. Now use continuity and compactness.
Thus the bound grows like $\theta$ while the input grows
only like $\sqrt\theta$. The choice of parameters works
simultaneously for all rows and dates.

In particular $|w_p|\le2|p|x_p\sum_q x_qx_{p-q}$.
The squared row identity (104) follows by expanding $|b_p|^2$.
The estimates (105)–(107) apply as well. There are two useful
sizes for the summable list $d_n$ bounding $R^2e_p$ in (107).
Write $R=2^n$.

* Directly, $R^2e_p(t)\le C R^{-2}$ for $R\le|p|<2R$,
  since a nonzero term requires $\rho\le b/R$.
* The particular list in §1.40.3 has order $R^{-1}$ for
  large $R$. Its first term is $R^{-2}\sum_p |p|^6e_p(0)$.
  Its second is $32M R^2\int_0^T H_n$ with $M=E(0)$ and
  $H_n=\sum_{2|p|\ge R}e_p$. This tail equals $E$ for
  $\rho\le2a/R$ and vanishes for $\rho\ge2b/R$.
  Since $E$ has order $\rho$ and $|dt|=2\rho\,d\rho$,
  its integral has order $R^{-3}$.

## What the signs record

Let $W_p(r,t)=\int_r^t w_p$. For a fixed $0\le r<t<T$ the
four-sign reading $m_p(r,t)$ is zero unless $W_p(r,t)>0$
and $e_p(t)>e_p(r)$. When both hold, it is
$\max(0,\min(-w_p(t),-e'_p(t)))$.

For all sufficiently late $t$, every row occupied at $t$ was
empty at $r$. If $w_p(t)<0$ then $e_p(t)>0$ and
$$
 W_p(r,t)=e_p(t)+2|p|^2\int_r^t e_p>0,\qquad
 e'_p(t)<w_p(t)<0 .
$$
Thus $m_p(r,t)=[-w_p(t)]_+$, with $[x]_+=\max(x,0)$.
The sum of the readings is exactly half the sum of absolute
work rates. To evaluate it put
$$
 L(\xi)=(2|\xi|^2-2)\phi(\xi)-\tfrac12\xi\cdot\nabla\phi(\xi).
$$
The input formula gives
$$
 \frac{w_p(t)}{\theta\rho^2}
      =L(\rho p)-\frac{\rho\theta'(\rho)}{2\theta}\phi(\rho p).
$$
The second term costs $O(\rho)$ in the Riemann sum.
If $L$ vanished identically, the radial profile $\phi(z)$ on
$a<z<b$ would solve $\phi'=(4z-4/z)\phi$. A positive solution
cannot vanish at $b$. Hence
$$
 \lim_{t\uparrow T}\rho\sum_p m_p(r,t)
   =\frac{\Theta}{2}\int_{\mathbb R^3}|L(\xi)|\,d\xi>0 .
$$
Even $\int_0^T\sum_p|w_p|$ is finite, since the sum has order
$1/\rho$.

The integrated test in (151) fails too. Write
$$
 d_p(t)=-W_p(t,T)=e_p(t)-2|p|^2\int_t^T e_p,\qquad
 V(t)=\sum_p|d_p(t)|.
$$
The heat payment gives $\sum_p d_p(t)=0$ and $V(t)\le2E(t)$.
For $b/\rho\le |p|\le 2b/\rho$ the entire passage through
the annulus is still to come. Here $e_p(t)=0$ and substitution
of $z=|p|\sqrt{T-y}$ in the heat integral gives
$$
 -d_p(t)=4|p|^{-4}\int_a^b z^5\theta(z/|p|)\phi(z)\,dz .
$$
The integral has a positive limit uniformly on this band.
There are at least a constant times $\rho^{-3}$ such keys,
by fitting a cube inside the rescaled band. This gives a lower
bound proportional to $\rho$ for $V(t)$.

## Where the equation is missing

These tests use the sizes of all ordered products, the work
balance and the heat payments. They do not enforce the phases
and directions in the actual input
$$
 B_p=-i\sum_q(p\cdot u_q)\Pi_p u_{p-q},
$$
where $\Pi_p$ projects onto $p^\perp$ at nonzero $p$.
For the real coefficients chosen here $B_p$ is purely imaginary.
Its work is zero in every row, in conflict with the computed
$w_p$. Even changing phases or directions while keeping these
sizes cannot give an unforced motion. Each row would be analytic
in time on $(0,T)$ by §1.20.15 and zero on a final interval,
hence zero throughout. The obstruction concerns deductions from
the displayed balances and inequalities alone.

## Try one radial profile

In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/annulus.py`. The
[calculation](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/annulus.py) chooses a smooth bump, fixes
its dilation by radial quadrature and counts lattice points by
squared length. It uses the logarithmic derivative of the correction
to evaluate both scaled sums after division by $\theta$. The work
sum should be zero to rounding error. The sum of the readings
approaches $\int |L|/2$, about $0.115077$ for this bump.
The last two lines sample the convolution near both boundaries.
These samples illustrate the separate uniform estimate above.
