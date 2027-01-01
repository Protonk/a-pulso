# Can we take the waves out of the instrument?

Give the observer a cube. Read the velocity at its centre and on
its six faces, all in the same frame. Repeat at every centre.

**Turn the cube.** At one frame the reading can change sign.
Yet any fixed orientation will tell us whether the motion reaches
$T$. The observer never needs to identify a Fourier mode.

This is a hand calculation for the [periodic problem](../paper/A-PULSO.md#111-the-problem-at-an-attained-instant).
The proof uses harmonics. The instrument uses velocity differences,
averages and a clock. The clock knows $T$. We can also
[let the water set a watch](water-clock.md) without telling it $T$.

## What to read

Take a [run](../APulso/TerminalRows.lean) on $[s,T)$ with viscosity
one. The prescribed projected force is continuous in $H^5$ through
$T$. Put $\tau=T-t$ and $\rho=\sqrt{\tau}$. Choose the cube's
orientation once. Centre the cube $C_\rho$ of displacements at zero
and give it side $2\rho$. Take the outward unit normal $n(h)$ on
each face. Write

$$
 \delta_h u=u(t,x+h)-u(t,x),\qquad
 L(t)=-\frac32\,\operatorname{avg}_{x,\ h\in\partial C_\rho}
            |\delta_h u|^2\big(\delta_h u\cdot n(h)\big).
$$

Average uniformly over the torus in $x$ and by area over all six
faces in $h$. Read $x+h$ periodically. A negative relative velocity
along the outward normal earns positive credit. Keep the sign
through both averages. These are faces in the space of **separations**.
We need no record of parcels crossing a box.

Start at any attained $r<T$. Give equal weight to each halving of
the time left. At $r<b<T$ read

$$
 M_r(b)=
 \frac{1}{\log((T-r)/(T-b))}
 \int_r^b L(t)\,\frac{dt}{T-t}.
$$

* If the motion [joins at $T$](../APulso/TerminalJoin.lean), $M_r(b)\to0$ as $b\uparrow T$.
* If it misses, $\liminf_{b\uparrow T}M_r(b)\ge 1/(12\cdot8192)$.

The signed average distinguishes the two possibilities. It needs
exact spatial averages and access to dates arbitrarily close to $T$.
There is no finite sampling guarantee here. Whether the unforced
motion from an attained endpoint lasts forever is a
[further question](../APulso/ForcedValue.lean).

## What do the faces measure?

At one date let $A$ average translations by $h$ in the **volume** of
$C_\rho$. Write $\langle\ ,\ \rangle$ for the normalized spatial
inner product. Set $B(u)=-\Pi[(u\cdot\nabla)u]$ and put

$$
 H=\langle u,(I-A)u\rangle,\qquad
 J=2\langle (I-A)u,B(u)\rangle.
$$

$H$ is half the mean squared velocity difference for a displacement
anywhere in the cube. $J$ is the contribution of advection to its
rate of change, holding the cube still. We claim $L=\rho J$.

On a closed attained prefix the $H^3$ bound gives a uniform bound
on $W_1(u)$, hence continuously differentiable fields in space.
Put $v=u(\cdot+h)$ and $R(h)=\operatorname{avg}_x |v-u|^2(v-u)$.
Using incompressibility and summing the repeated indices,

$$
 \frac12\operatorname{div}_h R
 =\operatorname{avg}_x (v_i-u_i)(v_j-u_j)\partial_j v_i
 =\langle u,B(v)\rangle+\langle v,B(u)\rangle.
$$

The terms starting with $v_i$ integrate to zero. Integrate
$u_i u_j\partial_j v_i$ by parts in $x$. Both fields are divergence
free, so the pressure projection leaves these pairings unchanged.

The two pairings exchange under $h\mapsto-h$. Thus the average
divergence over the cube is $4\langle Au,B(u)\rangle=-2J$ since
$\langle u,B(u)\rangle=0$. The divergence theorem gives the same
number as $3/\rho$ times the mean of $R\cdot n$ on the faces.
This gives the factor and the sign in $L$.

## Turn the cube in one frame

Take $T=s+4$ and the steady field

$$
 u=(\cos 2y,0,\cos 2x+\sin 2(x+y)),\qquad \rho(s)=2 .
$$

Prescribe the smooth force $g=-\Delta u-B(u)$ to keep the velocity
fixed. Only the vertical component has nonlinear acceleration. It is
$2\cos 2y\,(\sin 2x-\cos 2(x+y))$. The two occupied vertical
patterns contribute $-1,+1$ to the rate of the mean square by
advection. Thus $J$ is the averaging multiplier for the first
pattern minus that for the second.

Write $d(z)=\sin(z)/z$ with $d(0)=1$. In the cube's axes the
multiplier at wavevector $p$ is the product of $d(\rho p_i)$
over its three coordinates. At $t=s$ this gives

| Orientation | $J$ | Face reading $L=2J$ |
|---|---|---:|
| Coordinate axes | $d(4)-d(4)^2$ | $-0.4500$ |
| Turn through $\pi/4$ about the vertical | $d(4/\sqrt 2)^2-d(4\sqrt 2)$ | $+0.2310$ |

Both $4$ and $4\sqrt 2$ lie between $\pi$ and $2\pi$. Even if we
keep the first orientation and simply wait, $4$ in the first
formula becomes $2\rho$. As $2\rho$ drops below $\pi$ the sign
changes. **The entire velocity field is steady.** The clock moved
the faces.

Run `python3 -B examples/check_six_faces.py` from the root to
[compare the two waves with direct measurements](../examples/check_six_faces.py)
at the centres and faces. The spatial average in $x$ is exact for
this example on an eight by eight grid. The face averages use
midpoints. Try turning the cube through fifteen degrees.

What makes the two instruments agree about the end?

## Put the clock back in

Let the half side shrink with the remaining time. Write
$e_p=|\widehat u(p)|^2$, $\lambda_p=|p|^2$, $E=\sum e_p$ and
$Y=\sum\lambda_p e_p$. The row equation is

$$
 e'_p=-2\lambda_p e_p+w_p+f_p,
$$

where $w_p$ and $f_p$ are the contributions from $B(u)$ and the
force $g$. Let $\chi_p(\tau)$ be one minus the averaging multiplier.
Then $H=\sum\chi_p e_p$, $J=\sum\chi_p w_p$. Put $F=\sum\chi_p f_p$.
Since $0\le\chi_p\le2$, $|F|\le4\sqrt E\,\|g\|_0$ is bounded
uniformly by [the energy estimate](../paper/A-PULSO.md#1251-an-allowance-on-every-attained-interval).

Differentiate, remembering that $d\tau/dt=-1$.

$$
 \frac{d}{dt}\frac H\rho
 =\frac{1}{\rho}\left(J+F-\sum_p
  \left(2\lambda_p\chi_p+\partial_\tau\chi_p-
                   \frac{\chi_p}{2\tau}\right)e_p\right).
$$

For comparison, take $A=e^{2\tau\Delta}$. The factor two comes
from the square. We have $\langle u,Au\rangle=\|e^{\tau\Delta}u\|_0^2$,
so $H$ is how much mean square **heat alone** would remove by $T$
if we started it now. With $\chi_p=1-e^{-2\lambda_p\tau}$ the
first two terms in parentheses add to $2\lambda_p$ exactly. The
last costs at most $\lambda_p$. Our cube can afford to be less exact.

**For the cube the coefficient of $e_p$ inside the sum is at least
$\lambda_p/12$.** Here is the calculation. In the chosen axes put
$\xi=\rho p$, $q=|\xi|^2$, $Z=\xi\cdot X$ for $X$ uniform in
$[-1,1]^3$. Write $\chi=\mathbb E(1-\cos Z)$. Multiplying the
coefficient by $\tau$ gives

$$
 N=(2q-\tfrac12)\chi+\tfrac12\mathbb E(Z\sin Z).
$$

The second and fourth moments are $q/3$ and
$q^2/3-(2/15)\sum_i\xi_i^4$ by independence. For $0\le q\le6$
the elementary bounds on cosine and sine give

$$
 \frac q{12}\le\frac q6-\frac{q^2}{72}\le\chi\le\frac q6,
 \qquad \mathbb E(Z\sin Z)\ge\frac q3-\frac{q^2}{18}.
$$

Indeed $z^2/2-z^4/24\le 1-\cos z\le z^2/2$ and
$z\sin z\ge z^2-z^4/6$ for all real $z$, by successive integration.
Use the lower bound for $2q\chi$ and the upper one for $\chi/2$.
This gives $N\ge q/12+5q^2/36$.

For $q\ge6$ one coordinate has magnitude at least $\sqrt{q/3}$.
The product formula gives $\chi\ge1-\sqrt{3/q}\ge1/4$. Also
$2q-1/2\ge3q/2$ and $|\mathbb E(Z\sin Z)|\le\sqrt{q/3}\le q/4$.
Thus $N\ge q/4$. Both ranges give the claim since $q=\tau\lambda_p$.

Integrate the row identities first on finite lists on a closed
attained prefix, as in [the balance calculation](../APulso/CutBalance.lean).
The row derivatives from the right are continuous there up to the
right endpoint by taking a slightly longer prefix. Now pass to the
sum. Indeed $|N|\le C q$ by the second moment and
$|\sin z|\le |z|$. The sums of absolute work and force are
bounded there by $2E W_1(u)$ and
$2\sqrt E\,\|g\|_0$ as in [§1.42.8](../paper/A-PULSO.md#1428-a-rate-when-the-gap-is-zero).
These bounds give domination on each prefix. No derivative or
velocity at $T$ is used.

## Why one answer survives

Use $L=\rho J$ and $H\ge0$. Integrating the differential inequality
gives

$$
 \int_r^b L(t)\,\frac{dt}{T-t}
 \ \ge\ \frac1{12}\int_r^b\frac{Y(t)}{\rho(t)}\,dt
   -\frac{H(r)}{\rho(r)}-2\rho(r)\sup_{r\le t<T}|F(t)|.
$$

On a miss [the squared slope bound](../APulso/CutSlope.lean#L155-L159)
gives $\rho Y\ge1/8192$ at every sufficiently late date. The first
term on the right therefore grows at least as fast as
$\log((T-r)/(T-b))/(12\cdot8192)$ up to a fixed additive constant.
Divide by the logarithm.

On a join the absolute work bound above is uniform through $T$.
Then $J$ stays bounded and even $\int_r^T |J|/\rho$ is finite.
Dividing by the same logarithm gives zero.

This calculation leaves open whether a miss occurs. It gives the
same decision as [the test that follows individual rows](../paper/A-PULSO.md#14217-how-much-of-the-hand-must-stay-together).
Who received together and who supplied them are questions we can
still ask of [the other instrument](two-tallies.md).
