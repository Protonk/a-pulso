# How much energy can we hide?

Suppose every Fourier coefficient the older reader asks for is
consistent with the opening shear $A\cos x\,e_y$, $A>0$. Supply
a public upper bound $B^2/2$ on the true opening energy. How much
room can the bound leave for modes the reader never asked about?

Write $R=(B^2-A^2)/2\ge0$. Use [the same measurements and
normalization](one-projection.md) on an unforced coast.

* If $R<4A/\pi$, two finite Fourier projections suffice. They
  cannot both return to their opening values at a positive
  attained delay, for any completion passing the tests below.
* If $R\ge4A/\pi$, every finite list admits a smooth completion
  with simultaneous exact return at an arbitrarily short positive
  delay. This includes equality.

The first reader can refine opening data and leave the selected
measurements with refinable answers. The second sees those
measurements at the new cut. The bound on energy is supplied
only at the opening. This is a hand result for this particular
record. An upper bound on the norm of a state allows many
different states. Measuring its actual energy again would be a
different experiment.

## Two measurements below the threshold

Let $u_1,u_2,u_3$ denote velocity components, let
$E(t)=\|u(t)\|^2$, and put

$$
 q=2\langle u_2,\cos x\rangle,\qquad r=E-q^2/2,\qquad A=q(0).
$$

The energy law and the first eigenvalue give $E\le B^2 e^{-2t}/2$.
The $y,z$ average of $u_1$ is zero at each $x$ by incompressibility
and zero mean. We may subtract $q\cos x$ from $u_2$ in the stress
against any function of $x$. Using $2|ab|\le a^2+b^2$ gives

$$
 |q'+q|\le 2\operatorname{avg}|u_1(u_2-q\cos x)|\le r .
$$

Suppose the first measurement returns, $q(h)=A$. We claim

$$
 \int_0^h r(t)\,dt\le R(1-e^{-h}).                       \tag{1}
$$

For $R=0$ energy decay already forbids return. For $0<R\le4A/\pi$
change variables to

$$
 \xi=B(1-e^{-t}),\qquad X=\xi(h),\qquad s=A/B,\qquad
 y=q/(B-\xi).
$$

Then $|dy/d\xi|\le(1-y^2)/2$. Starting at $s<1$, the function
$w=\operatorname{atanh}y$ stays finite with $|dw/d\xi|\le1/2$,
since it could not diverge at a first contact with either endpoint.
Return implies $X<B-A$ and

$$
 w(X)-w(0)=\int_0^X \frac{A}{(B-\xi)^2-A^2}\,d\xi
 \ge AX/(2R)\ge 3X/8 .
$$

Working back from $X$ gives $w\ge w(0)+\xi/2-X/8$.
Use the tangent line to $\cosh$ at $w(0)$ and
$X<B-A=2R/(B+A)\le8s/3$. Its lower bound is positive, giving

$$
 1-y^2\le\frac{1-s^2}{(1+s\xi/2-sX/8)^2}.
$$

The integral of the reciprocal square is
$X/[(1-sX/8)(1+3sX/8)]\le X$ since $0\le sX/8\le1/3$.
As $r\,dt\le (B-\xi)(1-y^2)\,d\xi/2$, the integral is at most
$B(1-s^2)X/2=R(1-e^{-h})$, proving (1).

For the second measurement use $\langle u_2,f(x)\rangle$ with
$f$ an even rational trigonometric polynomial, $\|f'\|_\infty\le1$.
Test against $e^{(h-t)\Delta}f$. Heat keeps its derivative bounded
by one. If the opening data on the support of $f$ match the shear
and this measurement also returns, the stress bound above gives

$$
 A\langle\cos x,f\rangle(1-e^{-h})
 \le \tfrac12\int_0^h r(t)\,dt
 \le \tfrac R2(1-e^{-h}).
$$

Choose $f'$ approaching $-\operatorname{sign}(\sin x)$ in mean
by Fejér averaging, slight shrinkage and rational rounding.
The odd polynomials have periodic even primitives. By integration
by parts, $2A\langle\cos x,f\rangle$ approaches
$2A\operatorname{avg}|\sin x|=4A/\pi$. A finite choice contradicts
the last display when $R<4A/\pi$.

### Allow error in the opening readings

For $f=\sum_{k\ge1} f_k\cos(kx)$ it suffices to check

$$
 A f_1/2-\sum_{k\ge2} k^2 |f_k\langle u_2(0),\cos(kx)\rangle|>R/2 .
$$

Indeed $(1-e^{-k^2h})/(1-e^{-h})\le k^2$ for all $h>0$.
Use intervals for the true $A=q(0)>0$ and $R=(B^2-A^2)/2$,
checking also $R<4A/\pi$. Certify the derivative bound after
strict shrinkage by sampling a fine mesh with the explicit
second derivative bound $\sum k^2|f_k|$. This takes finitely
many positive-error readings on the shear record. At least one
strict difference at the new cut will be detectable by refinement.

## Every finite list at equality

Run the preparation on the shear record. Take an integer $L\ge1$
covering every frequency read or prepared. Choose an odd $n>L$
and put

$$
 F=2A\sin x-\alpha\sin(nx),\qquad 0<\alpha<2A/n .
$$

Since $|\sin(nx)|\le n|\sin x|$, $F$ has the sign of $\sin x$.
Integrating on the two half periods gives

$$
 \operatorname{avg}|F|=4A/\pi-2\alpha/(\pi n)<4A/\pi .
$$

The extra harmonic is invisible to the finite list. **It pays
for the strict slack at equality.** Put
$b=(F^2+\delta^2)^{1/4}$ and $c=F/b$. Add to the launch shear

$$
 \big(b(x)\cos(mz),\ -c(x)\cos(mz),\
       -b'(x)\sin(mz)/m\big) .
$$

The addition is divergence-free. Its energy is
$\operatorname{avg}(b^2+c^2+(b')^2/m^2)/2$. Take $\delta>0$
small, then the integer $m>L$ large. The energy is strictly
below $4A/\pi$ because the first two terms with the factor
$1/2$ tend in mean to $|F|$. All opening rows through $L$
are still those of the shear.

The $x,z$ velocity evolves independently as a planar flow.
The $y$ component is transported and diffused linearly by it.
Only $z$ frequencies divisible by $m$ occur. Reflection in $z$
makes the third component odd. Divergence and zero mean kill
the $z$ average of the first component. Thus only the second
component can appear through $L$. Its opening derivative there
is the low projection of

$$
 -A\cos x+(bc)'/2=-\alpha n\cos(nx)/2 ,
$$

which vanishes on the selected rows. This alone would only buy
a tangency. To obtain an **exact return**, replace $c$ by
$c+2\partial_x^{-1}v/b$, where $v$ ranges over the finite
real space of mean-zero trigonometric polynomials through $L$
and the primitive has zero mean. The low derivative becomes $v$.

Project the change in the second component onto that space and
divide by $h$. The resulting map of $v$ is affine because the
planar flow is unchanged. Its constant term tends to zero and
its linear part tends to the identity as $h\downarrow0$. It
suffices to take derivatives on a finite basis and at zero.
All these smooth launches have a common short interval by
taking the minimum for that finite list and using linearity.
Solve the affine system for zero change. Its solution $v(h)$
tends to zero, preserving the strict energy slack.

The actual launch may depend on the finite list and on $h$.
One completion has made **all** of the chosen readings return
together. No assertion is made about equality of the full
fields, or about an infinite-support measurement.
