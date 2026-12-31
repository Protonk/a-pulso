# What if the release changes sign?

Send six unit samples into [the wall calculation](wall.md), alternating
in sign and spaced one round trip apart, with zeros elsewhere. Use one
depth mode and forty steps per trip. Multiply each pulse by the head
drop at its own date and add. [Try it](wall.mjs). Keeping only weights
at lags shorter than two trips gives **−0.880**. Keeping the full
history gives **+0.248**. Both sets of weights are nonnegative.

The weir only discharges outwards. Why test a negative pulse? Take the
difference of two runs. Either one can have the greater discharge at
any given date. A sign rule for that difference gives a stability
estimate for the whole history.

## The claim and what it buys

Use the first $n\ge1$ odd depth modes, positive $g,H,W,r$ and a
constant time step $\Delta>0$. For any finite real list $q_1,\ldots,q_N$
set $q_i=0$ for $i\le0$ and use linear interpolation. Write $K_\Delta q$
for the drop at the right wall from that prescribed history, measured
relative to the sealed launch. Use the moving mean from the derivative
of transported volume, with the exact delay and **all** arrived returns.
We give the precise weights below.

For every nonzero list, in exact arithmetic,

$$
\sum_{i=1}^N q_i(K_\Delta q)_i >
\frac{\Delta}{2W}\left(\sum_{i=1}^N q_i\right)^2 .
$$

We call the left side work per step, omitting a common gravity factor.
For $r\Delta\le1/4$, including the browser range, the difference is
at least $\sigma\sum_i q_i^2$ where

$$
a=1/c,\quad c^2=\frac{8gH}{\pi^2}\sum_{j=1,3,\ldots,2n-1}j^{-2},
\qquad \sigma=\frac{a}{\pi^2}\min(1,War/\pi).
$$

For two discharge lists $q,q'$ with the same nondecreasing outlet law
and sealed elevations $s,s'$, let $e=q-q'$. The actual wall levels differ
by $s-s'-K_\Delta e$. Monotonicity at each sample gives
$\sum_i e_i(K_\Delta e)_i\le\sum_i e_i(s_i-s'_i)$.
Hence identical inputs give identical discharges. For $r\Delta\le1/4$
set $\lambda=\Delta/(2W)$. Multiply by $2\sigma$, insert the lower
bound and use $2\sigma e_i(s_i-s'_i)\le\sigma^2 e_i^2+(s_i-s'_i)^2$.
This is the implication checked by
[Water.WallWork.stability](../Water/WallWork.lean) given the work bound.

$$
\sigma^2\|e\|_2^2+2\sigma\lambda\left(\sum_i e_i\right)^2
\le \|s-s'\|_2^2,\qquad \|q-q'\|_2\le\|s-s'\|_2/\sigma.
$$

This bound holds on every finite horizon. We can use $1/\sqrt{gH}$
in place of $a$ in $\sigma$, since the odd inverse squares sum to
$\pi^2/8$. Refining time and adding depth modes preserve this weaker bound.

This is a calculation by hand for the linear response to discharge.
[Water.Wall.passive](../Water/Wall.lean) concerns the power $g\eta q$
leaving at a regular wall. It uses the actual elevation $\eta$.
Here we pair a prescribed flux with a **drop**. We make no claim
that the time approximation preserves the physical interior energy.

## One path and the complete series

Use the generating variable $z$ for a lag of one step. Set
$\zeta=1-z=x+iy$, $\delta=r\Delta$, $\chi=2Wa/\Delta$ and

$$
p_j=\frac{j^{-2}}{\sum_j j^{-2}},\quad
t_j=\frac1{\zeta+\delta j^2},\quad D_*=\sum_j p_j t_j,\qquad
b=\sqrt{\zeta/D_*}-\zeta=u+iv.
$$

The root is positive for real $\zeta>0$. In the notation of
[the wall](wall.md), $D_*=D(\zeta/\Delta)/(\Delta c^2)$ and
$b/\zeta=\psi(\zeta/\Delta)/a$.

For a travel time $d=k+f$ steps, $k$ a nonnegative integer and
$0\le f<1$, let $L(d)$ be the linear interpolant through the values
$z^k$ at integers. Its value and its mean over the next step are

$$
L(d)=z^k(1-f\zeta),\qquad
M(d)=\int_0^1 L(d+w)\,dw
=z^k\big[1-(f+1/2)\zeta+f^2\zeta^2/2\big].
$$

A path of length $\ell=d\Delta/a$ has propagation factor
$\exp[-\ell(\zeta/\Delta)\psi(\zeta/\Delta)]=e^{-db}$ after taking
out the travel time. Its immediate part multiplies $L$ and its memory
multiplies $M$. In units of $a$ the path and wall series are

$$
T(d,z)=e^{-db}\left[L(d)+\frac b\zeta M(d)\right],\qquad
R(z)=T(0,z)+2\sum_{m\ge1}T(m\chi,z).
$$

Thus $(K_\Delta q)_i=a\sum_{j=1}^i [z^{i-j}]R(z)\,q_j$.
**How much is due now?** At $z=0$ we have $\zeta=1$. Write $b_0$
for $b$ there, and $\epsilon_0=1$, $\epsilon_m=2$ for $m\ge1$.
The coefficient of $q_i$ in its own drop is

$$
aR(0)=a\sum_{m\ge0}\epsilon_m e^{-m\chi b_0}
\left[(1-m\chi)_++\tfrac12 b_0(1-m\chi)_+^2\right].
$$

Only paths shorter than one step enter, since $L$ at $z=0$ is
the falling half of a triangle. The browser's shortest round trip
exceeds thirty steps, leaving $a(1+b_0/2)$. For $\chi<1$ a returned
signal also contributes. The scalar solve then needs this entire
positive coefficient. The proof allows that case even though the
browser limits its step. It uses the exact odd weights and delays
throughout. Replacing the spectrum by fitted rates would require
checking the sign again.

For example, set $n=1$, $\chi=1/2$, $\delta=3$, outside the browser
range. Then $b=\sqrt{\zeta(\zeta+3)}-\zeta=1-z/4+O(z^2)$.
Only the paths with $d=0,1/2,1,3/2$ enter the first two coefficients.
Substituting gives

$$
R_0=\tfrac32+\tfrac54 e^{-1/2},\qquad
R_1=\tfrac78+\tfrac{91}{32}e^{-1/2}+3e^{-1}+\tfrac54 e^{-3/2}.
$$

For samples $1,-1$ the work in units of $a$ is $2R_0-R_1$, about
$0.534$. Leaving the return out of the current coefficient alone
gives $3-R_1$, about $-0.982$.

**Where the root lies.** Take $|z|\le1$, $z\ne1$, so $x>0$. Put
$m_0=\sum_j p_j|t_j|^2/|D_*|^2$. Cauchy–Schwarz gives $m_0\ge1$.
All $t_j$ lie in one quadrant, so $|D_*|\ge p_1|t_1|$.
As $|t_j|\le|t_1|$ and $p_1>1/2$, we have $m_0<4$. Writing
$1/D_*=X+iY$ gives $X\ge(x+\delta)m_0$ and $Y=ym_0$.

The factors of $\zeta/D_*$ have positive real parts and imaginary
parts of the same sign. The root is analytic in the disk. Squaring
its real and imaginary parts separately and using
$|\zeta|\,|1/D_*|\ge xX+yY$ gives

$$
x+u\ge\sqrt{xX}>x,\qquad |y+v|\ge\sqrt{yY}\ge|y|.
$$

Thus $u>0$, $yv\ge0$, and $v=0$ when $y=0$.
The reflected sum converges locally uniformly by exponential decay,
including on the circle away from $1$.

## Pair frequencies that give the same samples

Take $z=e^{-i\theta}$, $0<\theta\le\pi$. Conjugation covers the other
half of the circle. All frequencies $x_k=\theta+2\pi k$, $k\in\mathbb Z$,
give the same integer samples. Linear interpolation uses them with
weights $A_k=4\sin^2(\theta/2)/x_k^2$. Indeed $e^{i\theta d}L(d)$ is
periodic in $d$ with period one. Its coefficients in $e^{-2\pi i k d}$
are $\int_{-1}^1(1-|w|)e^{ix_kw}\,dw=A_k$, by joining the two
halves of a linear interpolation hat. The series converges absolutely.

Averaging each $e^{-ix_k d}$ over a step multiplies it by
$\zeta/(ix_k)$. With $P_k=b+ix_k$ we get
$T(d,z)=\sum_k A_k e^{-dP_k}P_k/(ix_k)$. Since $u>0$ and
$|P_k/x_k|$ is bounded, summing over paths in either order gives

$$
R(z)=\sum_k A_k\frac{P_k}{ix_k}\coth(\chi P_k/2).
$$

Opus 5.6 suggested testing the real part at each of these frequencies
and computing it with all reflections together. For $U=\chi u$ put

$$
G(B)=\frac{B\sinh U-U\sin B}{\cosh U-\cos B},
\qquad
\operatorname{Re} R(z)=\frac{4\sin^2(\theta/2)}{\chi}
\sum_k\frac{G(\chi(v+x_k))}{x_k^3}.
$$

$G$ is odd and positive on $B>0$ since $\sinh U>U$ and $\sin B\le B$.
A negative summand requires $k=-m<0$ and $v>2\pi m-\theta\ge\pi$.
Then $y>0$. Taking imaginary parts in $1/D_*=(\zeta+b)^2/\zeta$ gives

$$
y(u^2-v^2)=2xuv+|\zeta|^2[2v-(m_0-1)y]>0
$$

because $y\le1$ and $m_0<4$. Thus $u>v$. Pair this frequency with
$k=m-1$. The two arguments of $G$ are positive and ordered, with
sum at most $2\chi v<2U$. Also $x_{m-1}\le|x_{-m}|$. So the
positive member more than covers the negative one if $G$ increases
on $[0,2U]$.

To check this, write $C=\cosh U$, $S=\sinh U$. Differentiation gives

$$
(C-\cos B)^2G'(B)
=(C-1)(S-U)+(S+UC)(1-\cos B)-BS\sin B.
$$

For $0\le B\le2\pi$, $B\sin B\le2(1-\cos B)$ since
$\sin t-t\cos t\ge0$ for $0\le t=B/2\le\pi$, by differentiation.
Now $UC\ge S$ gives the sign. For $2\pi<B\le2U$ we have $U>3$.
Here $C-1>3U$ and $S>3U$, by the Taylor series at 3 and increasing
derivatives thereafter. The first product alone exceeds $2US$.
This proves strict increase and completes the pairing. Every other
pair already has positive sum. Thus $\operatorname{Re}R(z)>0$ off $1$.

## What survives at frequency zero?

Take $\xi=-\log z$ near $1$ in the closed disk and $P=b+\xi$.
As $\xi\to0$,

$$
P\sim L_0\sqrt\xi,\qquad L_0^2=\left(\sum_j p_j/(\delta j^2)\right)^{-1}.
$$

Indeed $\zeta=\xi+O(\xi^2)$ and $D_*$ tends to $1/L_0^2$.
Linear interpolation gives $L(d)=e^{-\xi d}(1+O(|\xi|^2))$ uniformly
in $d$, by expanding just $e^{\xi f}(1-f+fe^{-\xi})$.
Integrating gives $M(d)=e^{-\xi d}(\zeta/\xi+O(|\xi|^2))$.
Thus $T(d,z)=e^{-dP}(P/\xi+O(|\xi|^{3/2}))$.
Since $\operatorname{Re}\xi\ge0$, $\operatorname{Re}P$ is bounded
below by a positive multiple of $\sqrt{|\xi|}$. Summing the errors
over all returns costs $O(|\xi|)$. Expanding $\coth$ now gives

$$
R(z)=\frac P\xi\coth(\chi P/2)+O(|\xi|)
=\frac{1+z}{\chi(1-z)}+\frac{\chi L_0^2}{6}+o(1).
$$

Subtract the first term on the right. It is purely imaginary on the
circle off $1$, so the remainder has continuous strictly positive
real part on the whole circle. Multiply that real part by
$|\sum_j q_j e^{-ij\theta}|^2$ and average over a period. By
orthogonality this gives the causal quadratic form of the remainder.
One may first integrate on a circle of radius $\rho<1$ and let
$\rho\uparrow1$, since only finitely many coefficients enter.
The average is strictly positive for a nonzero list. The removed
term has coefficients $1/\chi,2/\chi,2/\chi,\ldots$, contributing
$(a/\chi)(\sum_i q_i)^2$ on restoring units. This proves the first claim.

## A margin for the browser

For $\delta\le1/4$,
$|b+\zeta|^2\le|\zeta|\,|\zeta+\delta|/p_1<9$, hence $0\le v<\pi$
on the chosen semicircle. All frequencies contribute nonnegatively.
Retain just $k=0$, of weight at least $4/\pi^2$. Write
$V=\theta+v$ and $B=\chi V$. Its real part before weighting is

$$
\frac V\theta\frac{\sinh U-U\sin B/B}{\cosh U-\cos B}
\ \ge\ \frac V{4\theta}\min(U,1).
$$

For the inequality split the denominator into $(C-1)+(1-\cos B)$.
The ratio $(S-U)/(C-1)$ increases since $U S\ge2(C-1)$ by the
power series. For $U\le1$, $S-U\ge U^3/6$ and
$C-1\le (6/11)U^2$ by a geometric bound on the series.
Also $3\sin B\le B(2+\cos B)$. Up to $2\pi$ differentiate the
difference and use the half-angle bound above. Beyond $2\pi$ use
$B>3$. Thus $U(1-\sin B/B)\ge U(1-\cos B)/3$.

Finally $uV/\theta\ge\delta/(2\pi)$. For $\theta\ge\pi/2$ this
follows from $x\ge1$ and $u\ge\sqrt{x(x+\delta)}-x\ge\delta/3$.
For $\theta\le\pi/2$, $Y/X\le y/x$ puts the argument of the root
at most that of $\zeta$, so $xv\le yu$. Taking imaginary parts of
$(\zeta+b)^2=\zeta/D_*$ gives

$$
2(x+u)(y+v)=y(X+xm_0)\ge y(2x+\delta),
\qquad 4uV\ge4u(y+v)\ge y\delta\ge2\theta\delta/\pi.
$$

Since $\chi\delta=2War$, the real part of the remainder is at least
$\sigma/a$. Integrate as before to obtain the stated margin.

## Three work readings from the same samples

Run `node examples/freeboard/signed-work.mjs`. The [check](signed-work.mjs)
takes the browser weights, subtracts both terms of the bound from the
symmetric work matrix and tests its Cholesky pivots. It uses four
depth counts and four time steps, including an irrational number of
steps per round trip. These are floating-point tests.

For a separate control outside the browser range take one depth,
$\Delta=a=1$, $W=2$ and $r=400$. Prescribe the samples $(0,1,0,-1)$
three times, then $0$, at spacing $1/3$. Join by straight segments.
At integer times we observe $(0,-1,0,1,0)$. Joining just these five
observations gives a second drive.

For either drive let $V$ be its primitive from zero, vanishing before
launch. Through time four no reflected pulse does work. The drop is

$$
q(t)+\sum_{k=0}^3 b_k[V(t-k)-V(t-k-1)],\qquad
1+\sum_{k\ge0}b_k z^k=\sqrt{1+400/(1-z)}.
$$

Integrate the product with $q$ over the four seconds. Each piece is
cubic at most. For the finer drive, $\int q^2=4/3$ and the four
integrals against the primitive differences are $(-13,17,3,-7)/72$.
Squaring the series to read off $b_k$ gives work
$(109-359953013/(160801\sqrt{401}))/72$, about **−0.039**.
The coarser drive gives **+10.538**. The sum at the integer dates
using the coarse interpolation gives $2+b_0-(b_1+b_2)/2$, about
**+12.283**. The all-step sign rule concerns this last measurement.
