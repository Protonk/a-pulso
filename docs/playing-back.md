# Playing a flow back to itself

Keep an exact recording of half a flow. Intervene on the other half.
Does it matter if the recorded half can respond?

**Yes, even on an unforced coast.** A kicked wave initially decays at
the same rate in both experiments. At time $1/8$ playback leaves about
$88.25\%$ of the amplitude. For $0<|\varepsilon|\le10^{-3}$ the full
nonlinear flow has more than $110\%$ of the starting amplitude in
that wave. Total kinetic energy decreases throughout the coast.

**What has been checked.** [Section 1.11](../paper/A-PULSO.md#111-playing-a-flow-back-to-itself)
and the [Lean statements](../paper/Check.lean) now cover the unforced
experiment, including the split, the first return, strict comparison
at every positive time and the [finite gain](../APulso/TripBounds.lean)
for either sign. The paper shifts the origin in $y$ to use a cosine
shear, measures the velocity without dividing by the kick and obtains
the energy estimate directly from the decaying shear. This note retains
the earlier sine and vorticity calculation. The maintained shear and
linearized growth below remain outside the checked argument.

## Which half gets to respond?

Use the [periodic conventions](switch-off.md), with planar velocity
independent of $z$. Put $B(u,v)=-\Pi((u\cdot\nabla)v)$ with $\Pi$ the
Leray projection. Take

$$
X=20\sin(2y)e_x,\qquad Y=\cos x\,e_y,\qquad U(t)=h(t)X .
$$

Choose either $h=e^{-4t}$ with zero force or $h=1$ with the steady
force $4X$. In each case $U$ is the exact unedited solution. Give it
the kick $\varepsilon Y$ at zero and keep the chosen force unchanged.
The resulting fluid $u$ reaches every finite horizon by
[planar regularity](https://virtualmath1.stanford.edu/~ryzhik/notes-256B-24.pdf#page=55).
Restarting unforced at any attained planar state also gives a global
solution. The amplitude comparison gives no ordering of fresh lifetime
readings $G$.

The flow is $\pi$-periodic in $y$. Split $u=E+O$ into Fourier rows
$(m,2j)$ with $j$ even and odd respectively. We suppress the zero
third index. Equivalently, translate by $\pi/2$ in $y$ and take the
half-sum and half-difference with the original. Products add the indices,
so the exact equations are

$$
\begin{aligned}
 E'&=\Delta E+B(E,E)+B(O,O),\\
 O'&=\Delta O+B(E,O)+B(O,E)+f .
\end{aligned}
$$

* **Playback.** Prescribe the entire unedited $O=U$ after the kick.
  The recorded load $B(U,U)$ vanishes identically. Thus
  $E=\varepsilon e^{-t}Y$ exactly.
* **Live.** Evolve both equations. The even field and its first time
  derivative at zero agree with playback. The two mixed terms have
  already changed the odd field's derivative.

Playback describes a modified system. Its combined velocity generally
fails the Navier–Stokes equation. There is a way to eliminate the odd
field faithfully. For instance, in the linearization about $U$, let
$p,q$ be the even and odd perturbations with $q(0)=0$, and write
$M(t)v=B(U(t),v)+B(v,U(t))$. Then

$$
p'=\Delta p+M(t)q,\qquad q'=\Delta q+M(t)p .
$$

Each isolated equation is heat flow when its partner is held at zero.
Solving the second gives the entire returning contribution in the first,

$$
M(t)q(t)=\int_0^t M(t)e^{(t-s)\Delta}M(s)p(s)\,ds .
$$

Given the equations, the original trajectory suffices to construct
this operator. Replaying the original load sets the whole integral to
zero. At finite amplitude the odd equation is still linear in $O$ given
a smooth even path, so one can likewise solve it against each proposed
path and return $B(O,O)$.

## Two rows and a bound on all the others

Write $u=U+\varepsilon w$, with $w(0)=Y$. For a nonzero kick the
[exact difference equation](background.md#the-equation-for-the-effect)
is

$$
 w'=\Delta w+M(t)w+\varepsilon B(w,w).
$$

Setting $\varepsilon=0$ in this equation gives the linearized experiment.
Write $w_x,w_y$ for velocity components and
$\omega=\partial_x w_y-\partial_y w_x$ for vorticity. Take Fourier
coefficients by normalized integration against $e^{-i(k_1x+k_2y)}$. Define

$$
 a_j=2\operatorname{Im}\widehat\omega(1,2j),\qquad
 d_j=1+4j^2,\qquad c_j=1-4/d_j .
$$

Reflection in $x$ followed by translation by $\pi/2$ in $y$ preserves
the data and force, with the $x$ component of velocity changing sign
under reflection. Thus $\omega(-x,y+\pi/2)=-\omega(x,y)$, giving
$a_{-j}=(-1)^j a_j$ by reality. In particular $\widehat\omega(1,0)$
is purely imaginary and $a=a_0=2\langle w_y,\cos x\rangle$ measures
the signed amplitude of the kick in units of its initial value.

The mixed terms in the vorticity equation are
$-20h\sin(2y)\partial_x(1+4\Delta^{-1})\omega$,
since $w_y=\partial_x\Delta^{-1}\omega$. Multiplication by the sine
shifts $j$ by one. Put $r_j=2\operatorname{Im}\widehat{\operatorname{curl}B(w,w)}(1,2j)$.
Then

$$
 a_j'=-d_j a_j+10h(c_{j+1}a_{j+1}-c_{j-1}a_{j-1})+\varepsilon r_j .
$$

In particular, with $b=a_1$,

$$
\begin{aligned}
 a'&=-a+4hb+\varepsilon r_0, & a(0)&=1,\\
 b'&=-5b+10h(3a+c_2a_2)+\varepsilon r_1, & b(0)&=0 .
\end{aligned}
$$

Since $B(Y,Y)=0$, we get $a'(0)=-1$ and $b'(0)=30$. Also $r_0'(0)=0$.
Indeed, $w(0)$ and $w'(0)$ are supported on $x$ frequencies $\pm1$,
so differentiating the quadratic term gives only $0,\pm2$ there.
It follows that

$$
 a''(0)=1+4\cdot30=121,\qquad a_{\rm playback}''(0)=1 .
$$

This is the first trip back to the original wave. To follow it for a
positive duration we need to control $a_2$ in the second equation.
The difference of enstrophy and four times kinetic energy does this.

Use normalized spatial norms and write $D_k=|k|^2$. Set

$$
 J=\|\omega\|_2^2-4\|w\|_2^2
   =\sum_{k\ne0}(1-4/D_k)|\widehat\omega(k)|^2 .
$$

For the full fluid the advective terms cancel separately in the
energy and enstrophy balances. The force and $U$ lie on $D_k=4$,
where the weight is zero. Hence the full quadratic form equals
$\varepsilon^2 J$ and its dissipation gives

$$
 J'+2J=-2\sum_{k\ne0}(D_k-1)(1-4/D_k)|\widehat\omega(k)|^2\le0 .
$$

The same identity holds in the linearization. Indeed, the nonlinear
term in the equation for $w$ alone contributes zero to $J'$ for
every smooth planar $w$, so its multiplier can be set to zero.

Among nonzero rows only $(\pm1,0)$ have $D_k<4$ in this lattice.
They contribute $-3a^2/2$. The four rows $(\pm1,\pm4)$ contribute at least
$c_2a_2^2$ by the symmetries above. Consequently

$$
 -\tfrac32 a^2+c_2a_2^2\le J(t)\le -\tfrac32 e^{-2t},
 \qquad a\ge e^{-t},\qquad
 |c_2a_2|\le\sqrt{39/34}\,a<1.1a .
$$

Continuity fixes the positive sign of $a$. In fact $a(t)>e^{-t}$ for
every $t>0$ with either choice of $h$, for any nonzero kick. Since
$b'(0)=30$, a row with $D_k=5$ immediately makes $e^{2t}J(t)$ strictly
decrease, and it can never recover that loss. To exceed the starting
amplitude we use $b'+5b\ge19ha+\varepsilon r_1$, now proved without
truncating the flow.

## A finite kick after switch-off

Take $h=e^{-4t}$, $T=1/8$ and $0<|\varepsilon|\le10^{-3}$.
In the energy balance for $w$, only $-\langle w_x w_y,\partial_y U_x\rangle$
can supply energy. Since $|\partial_y U_x|\le40$,

$$
 \|w(t)\|_2^2\le\tfrac12 e^{40t}\le\tfrac12 e^5\qquad(0\le t\le T).
$$

Taking curl of the divergence of $w\otimes w$ costs at most $D_k$
at row $k$. The Fourier coefficient of the tensor has norm at most
$\|w\|_2^2$ by integration. Thus $|r_j|\le 2d_j\|w\|_2^2$,
so $|\varepsilon r_0|\le0.15$ and $|\varepsilon r_1|\le0.75$.
It follows that

$$
 b'+5b\ge19e^{-5t}-0.75\ge17e^{-5t},\qquad b\ge17t e^{-5t}.
$$

Integrating $(e^t a)'\ge68t e^{-8t}-0.15e^t$ gives

$$
 a(T)\ge e^{-1/8}
 \left[1+\tfrac{17}{16}(1-2/e)-0.15(e^{1/8}-1)\right]>1.1 .
$$

The elementary bounds $2.7<e<2.72$ and $e^{1/8}<1.135$ suffice.
Thus the wave first declines, then exceeds its starting size. In
particular $\|E(T)\|_2>\|E(0)\|_2$. The work
$\int_0^T\langle E,B(O,O)\rangle\,dt$ paid for that increase and
for the viscous losses of $E$. The recording supplied zero work.

## With the shear maintained

Take $h=1$ and the **linearized** experiment. Then
$a'=-a+4b$ and $b'\ge-5b+19a$. Solving the comparison system gives

$$
 a(t)\ge e^{-3t}\left(\cosh(4\sqrt5\,t)
      +\frac{1}{2\sqrt5}\sinh(4\sqrt5\,t)\right).
$$

Indeed the comparison matrix has diagonal $(-1,-5)$ and positive
off-diagonal entries $(4,19)$, so its exponential preserves
coordinatewise inequalities. This proves exponential growth in the
live linearization where playback predicts exponential decay.
It is a case of [Kolmogorov flow instability](https://arxiv.org/pdf/2011.02244#page=15).
The estimate exhibits a specific kick and the response in that very
wave. It establishes neither oscillatory flutter nor indefinite growth
of a finite perturbation.

This experiment begins with a prepared shear. The return load is
produced by the flow. How to prepare both participants without supplying
either directly remains a separate question.
