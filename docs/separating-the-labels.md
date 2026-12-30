# Can the two cross-ratios start to separate?

The [shared-row calculation](one-shared-row.md) brings two
frequency labels together. Here we let them separate by $te$ and
look at the first variation. The parameter $t$ measures separation
of labels. All comparisons concern a single date.

## Which comparison?

Take a connected open set of real $k\ne0$. Let $v(k),w(k)$ be
continuously differentiable complex vectors perpendicular to $k$
with equal positive lengths. As in the first calculation suppose
$v,\bar v,w,\bar w$ give four distinct lines. For each direction
$e$ in an open cone use the triples

| Frequency | First field | Second field |
|---|---|---|
| $-k$ | $\bar v(k)$ | $\bar w(k)$ |
| $k-te$ | $v(k-te)$ | $w(k-te)$ |
| $te$ | $c_e(t)=C_e+t c'_e+o(t)$ | $d_e(t)=E_e+t d'_e+o(t)$ |

The third vectors are perpendicular to $e$ and have equal lengths
with nonzero limits. **The same third vectors serve all $k$.**
We impose no regularity in $e$.

Write $v_-=v(k-te)$ and suppress $e$ on the third vectors. Require
agreement between the fields of the imaginary parts of

$$
 (e\cdot\bar v)(v_-\cdot c),\qquad
 (e\cdot v_-)(\bar v\cdot c),\qquad
 (k\cdot c)(\bar v\cdot v_-)
$$

through the constant and linear terms in $t$. The original first
two transfers have factors $-t,t$ from transversality. We compare
them **after dividing** by those factors. In particular we use
information through order two in the undivided first two transfers.

**Claim.** Under these assumptions the cross-ratio $X(k)$ is
constant. In particular $X(k-te)-X(k)$ has zero first variation.
The assumptions include the identification of the two approaching
families by genuine conjugation at the meeting. That identification
is an extra hypothesis relative to the integer problem.

For comparison, agreement through first order in the **undivided**
transfers alone allows $X$ to separate immediately. We give an
[example below](#what-if-we-stop-one-coefficient-earlier).

## At the meeting

Use $J=\widehat k\times$ and put

$$
 M_v=\Re(vv^*),\qquad h_v=\Im(\bar v_1 v_2)
$$

in a positively oriented real orthonormal frame of $k^\perp$.
Then $(e\cdot\bar v)v=M_v e+i h_v J e$. Both $h_v,h_w$ are nonzero
because each field and its conjugate are independent. The real
matrix $\Delta=M_v-M_w$ is transverse and traceless. It has rank
two since equality of the two matrices would identify the two
fields up to phase and possible conjugation.

The third comparison gives $k\cdot\Im(C-E)=0$ for all $k$, so
$\Im C=\Im E$. Summing the first two gives $\Im C\cdot\Delta_k e=0$.
For two nonparallel, nonorthogonal labels $k,l$ the polynomial

$$
                    \det(e,\Delta_k e,\Delta_l e)
$$

is nonzero. Differentiate at $e=k$. The image of $\Delta_k$ is
$k^\perp$ and $\Delta_l k$ is nonzero and cannot be parallel to
$k$ since it belongs to $l^\perp$. Thus $C,E$ are real for generic
$e$, using also $e\cdot C=0$. In what follows generic directions
can exclude proper polynomial zero sets.

Subtract the first two comparisons. Wherever the quotient is defined,

$$
           \frac{h_v(k)}{h_w(k)}
           =\frac{k\cdot(e\times E_e)}{k\cdot(e\times C_e)} .
$$

For different $e$ these rational functions agree on an open subset
of $k$ and hence identically. A nonconstant quotient would have
one fixed reduced denominator plane containing every generic $e$.
Thus it is constant. Transversality and equal lengths make the
constant $1$ or $-1$. In the second case replace the entire second
field by its negative conjugate. This preserves the tested imaginary
parts and inverts $X$. We now have $h_v=h_w$ and $E=C$.

## The possible turn

In the real frame set $u_\pm=(v_1\pm i v_2)/\sqrt2$ and use the
same convention for $w_\pm$. Their squared magnitudes are determined
by $|v|^2$ and $h_v$, so the two fields have matching magnitudes
in these coordinates. Neither component vanishes since then the
two matrices $M_v,M_w$ would coincide. Locally write

$$
 w_\pm=e^{i(\phi\pm\theta)}u_\pm,\qquad
 L=\log|u_+/u_-|,\qquad \Sigma=\arg u_++\arg u_- .
$$

Thus $w$ is $v$ rotated in its plane and multiplied by a phase.
Here $\tanh L=-2h_v/|v|^2\ne0$ and $\sin\theta\ne0$ by the
distinct-line hypothesis.

Use $\partial=\partial_e$. The third comparison at first order gives

$$
 \begin{aligned}
 (k\cdot C_e)(A(k)\cdot e)&=k\cdot G_e,\\
 A&=\frac{\Im(w^*\nabla w-v^*\nabla v)}{|v|^2}
   =\nabla\phi+\tanh L\,\nabla\theta,\qquad
 G_e=\Im(d'_e-c'_e).
 \end{aligned}
$$

The moving frame contributes equally to both terms in the difference
since the component magnitudes agree. Choosing three independent
directions expresses the components of $A$ as homogeneous rational
functions of degree zero, with at most three linear denominator
factors in $k$. A pole in any component survives in $A\cdot e$ for
generic $e$. It would again give a fixed plane containing every such
$e$. Hence $A$ is constant, also across the omitted planes by
continuity. Translating the second field by multiplying its vector
at frequency $j$ by $\exp(-iA\cdot j)$ preserves every triple product
and the cross-ratio. This sets $A=0$ and $\Im d'=\Im c'=g_e$.

## What the other two comparisons require

The difference of the first two variations for the first field is

$$
         2 h_v J e\cdot\Re c'-C\cdot\partial(h_v J e).
$$

The derivative term is common to both fields. Varying $k$ gives
$\Re c'=\Re d'$. The sum of the two variations for the first field is

$$
       2 g_e\cdot M_v e-2 C\cdot Q_v(e)e,\qquad
       Q_v(e)=\operatorname{sym}\Im\big[(\partial v)v^*\big],
$$

where $\operatorname{sym}$ averages with the transpose.
Consequently

$$
 g_e\cdot\Delta_k e=C_e\cdot\Lambda_k(e)e,\qquad
 \Lambda=Q_v-Q_w .                                           \tag{1}
$$

Since $Q_v(e)k=h_v J e/2$ by differentiating $k\cdot v=0$, the
difference is transverse. Its trace vanishes by $A=0$.

For a symmetric transverse matrix put
$Z(M)=M_{11}-M_{22}+2iM_{12}$. If the real frame is $f_1,f_2$,
its angular derivative $\omega=f_2\cdot\partial f_1$ changes the
two component derivatives to $\partial u_\pm\pm i\omega u_\pm$.
The terms in $\omega$ cancel in
$iZ(Q_v)=(\partial u_+)\bar u_--u_+\partial\bar u_-$. Thus

$$
 \begin{aligned}
 Z(M_v)&=2u_+\bar u_-,&
 \frac{Z(Q_v)}{Z(M_v)}&=\frac{\partial\Sigma-i\partial L}{2},\\
 Z(M_w)&=e^{2i\theta}Z(M_v),&
 \frac{Z(Q_w)}{Z(M_w)}&=\frac{\partial\Sigma+2\partial\phi-i\partial L}{2}.
 \end{aligned}
$$

Multiplication on the left by $J$ acts as $i$ in the $Z$ coordinate
of a traceless symmetric matrix. Using
$e^{2i\theta}/(1-e^{2i\theta})=-1/2+i\cot\theta/2$ gives

$$
 \Lambda_k(e)=\big[(\alpha_k\cdot e)I+(\beta_k\cdot e)J\big]\Delta_k,
 \quad
 \alpha=\tfrac12\nabla(\Sigma+\phi),\quad
 \beta=-\tfrac12(\nabla L+\cot\theta\,\nabla\phi).
$$

## Why a different third vector for each direction is still too little

In (1) regard $C_e,g_e$ as six real unknowns, each vector
perpendicular to $e$. All rows as $k$ varies belong to a
finite-dimensional space of polynomial rows in $e$. Keep a basis.
The system has a nonzero kernel for generic $e$, so all maximal
six-column minors vanish identically. Over the rational function
field in $e$, choose a nonzero kernel vector and clear denominators.
We can take polynomial vectors $U(e),V(e)$ in place of $C_e,g_e$
with $U$ homogeneous and $V$ homogeneous of degree one higher if
nonzero. Indeed separate the solution into homogeneous parts paired
with this degree offset in (1). A solution with $U=0$ forces $V=0$
by the two $\Delta$ tests at the meeting.

Put $h=f_1-i f_2$, $h'=f_1+i f_2$, so $Jh=i h$.
Then $\Delta=d h\otimes h+\bar d h'\otimes h'$ with
$d=Z(\Delta)/4\ne0$. Extend the polynomial identity in $e$ to
complex directions and restrict to $h'\cdot e=0$. Canceling
$h\cdot e$ gives

$$
          h\cdot V(e)=[(\alpha+i\beta)\cdot e]\,h\cdot U(e).
                                                               \tag{2}
$$

This divisibility by $h\cdot U$ holds for generic **independent**
null directions $h,h'$. Here is the passage from real $k$.
In the binary quadratic coordinates of the [first calculation](one-shared-row.md#two-null-directions)
write $h=s^2,h'=t^2,e=t\psi$. Put $P=h\cdot U(e)$ and
$Q=h\cdot V(e)$. The coefficient columns in $\psi$ of
$\psi_1 P,\psi_2 P,Q$ have all three-row minors zero by (2).
These are polynomial identities in $s,t$. The real planes give
a complex parameter on an open set and a fractional linear
transformation of its conjugate. For example in the parametrization
$(1-z^2,i(1+z^2),2z)$ of the null conic, conjugation replaces
$z$ by $-1/\bar z$. Clearing denominators gives a polynomial
identity in $\Re z,\Im z$, hence in independent $z,\bar z$.
Thus all the minors vanish for independent null directions.
Generically $P$ is nonzero, since otherwise $U$ would vanish.
The first two columns are then independent and the quotient is
linear on the plane. No extension of the coefficient fields $v,w$
to complex frequencies was used.

Suppose $U(e),V(e)$ are independent at generic $e$. Fix a generic
$h'$. The divisibility holds except for finitely many null lines
$h$. For generic non-null $e$ in the plane $h'^\perp$, every root
of $h\cdot U(e)=0$ on the null conic must be exceptional. Otherwise
$h$ also annihilates $V(e)$, making it parallel to the non-null
vector $e$. A nonzero quadratic with both roots in a fixed finite
set has only finitely many projective possibilities. Thus the
polynomial $U(e)$ lies on one fixed line throughout the plane.
Indeed a finite union of proper polynomial zero sets cannot cover
the plane. Orthogonality makes that line $h'$ itself. A generic
$e$ belongs to two distinct such planes, a contradiction.

It follows that $V(e)=m(e)U(e)$ for a rational function homogeneous
of degree one, allowing $m=0$. The restriction of $m$ to a generic
plane $h'^\perp$ is linear by (2). In a reduced fraction a
positive-degree denominator would have a zero on every projective
line. A generic line from this family avoids the finitely many
common zeros of numerator and denominator. Indeed coprime
plane forms have only finitely many common projective zeros, by
eliminating one variable in affine charts, and each point lies on
at most two of these lines. This rules out the denominator.
Write $m(e)=b\cdot e$ for a real constant vector $b$.

Return to (2) and its conjugate on the actual real family. Outside
the exceptional set where the restriction of $h\cdot U$ is zero
identically, we get

$$
      \alpha-b+i\beta=\lambda h',\qquad
      \alpha-b-i\beta=\mu h .
$$

Substitute in (1) and cancel $(h\cdot e)(h'\cdot e)$ to get

$$
                (d\lambda h+\bar d\mu h')\cdot U(e)=0
                \qquad\text{for all }e .
$$

The values of $U$ span at least two dimensions, by $e\cdot U(e)=0$.
Their fixed annihilator has no nonzero intersection with $k^\perp$
for generic $k$. Hence $\alpha=b,\ \beta=0$ on a dense set and
by continuity everywhere in the local frame.

## What has been determined?

A common translation of both fields by $\exp(-ib\cdot k)$ sets
$\alpha=0$. With the earlier translation of the second field, we
have obtained the three identities suggested in the discussion,

$$
 \nabla\phi=-\tanh L\,\nabla\theta,\qquad
 \nabla L=-\cot\theta\,\nabla\phi,\qquad
 \nabla\Sigma=-\nabla\phi .
$$

Solving the two component equations gives $w=A_0 v+B_0\bar v$ with

$$
 A_0=e^{i\phi}(\cos\theta+i\coth L\,\sin\theta),\qquad
 B_0=-i e^{i(\phi+\Sigma)}\frac{\sin\theta}{\sinh L}.
$$

In fact both coefficients are constant in these translated fields.
The first two gradient identities give
$d\log|\sinh L|=\cot\theta\,d\theta$, which fixes the real ratio
in $B_0$. The last fixes its phase. In $e^{-i\phi}dA_0$ the real
part is $-\sin\theta(d\theta+\coth L\,d\phi)=0$. The imaginary
part reduces to
$\cos\theta(\coth L-\tanh L-\tanh L/\sinh^2 L)d\theta=0$.
Uniqueness of the coefficients joins the local answers.

In particular

$$
       X=\frac{|B_0|^2}{|A_0|^2}
        =\frac{\sin^2\theta}{\sinh^2 L+\sin^2\theta}
$$

is constant. Undoing the translations preserves it and undoing
a negative conjugation only takes its reciprocal.

The original lattice problem leaves a precise gap. Separate
algebraic continuations of two lists can have the same cross-ratio
at their meeting without having the conjugate values used in the
first row of the table. It remains to determine what the common
third row can require of those two continuations.

## What if we stop one coefficient earlier?

Choose a small ball with $0<k_1<\pi/2$ and a smooth positively
oriented frame of $k^\perp$ there. In the component notation above set

$$
       u_+=2,\qquad u_-=1,\qquad
       \theta(k)=k_1,\qquad \phi(k)=-3k_1/5,\qquad
       w_\pm=e^{i(\phi\pm\theta)}u_\pm .
$$

Here $k_1$ is the first Cartesian coordinate of the frequency.
The two fields agree in norm and signed area. For each $e$ choose
any real unit $C_e\perp e$ and set

$$
 c_e(t)=C_e+it(\widehat e\times C_e),\qquad
 d_e(t)=\operatorname{Rot}_{\widehat e,t^2}\, c_e(t),
$$

using a real rotation through $t^2$ about $\widehat e$.
Both third vectors have the same length, value at zero and first
derivative. For small positive $t$ they too give four distinct
lines with their conjugates. Their ellipses have unequal axes,
and the small rotation changes the directions of those axes.

The two transfers carrying explicit factors of $t$ agree through
first order because $C_e$ is real and $h_v=h_w$. The third one
also agrees through first order since $\tanh(\log 2)=3/5$ gives
$A=0$ and the common derivative gives $G_e=0$. Yet

$$
           X(k)=\frac{\sin^2 k_1}{9/16+\sin^2 k_1}
$$

has positive first derivative in $k_1$. Thus $X(k-te)-X(k)$
has a nonzero linear term whenever $e_1\ne0$. The extra information
in (1) is essential. This example concerns only the truncated
comparisons. It gives no pair of fields agreeing in every exact
transfer.
