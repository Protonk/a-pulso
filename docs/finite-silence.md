# An empty row after a cancellation

Can **every** output of the nonlinearity vanish at a date
of unforced motion, even though some input pair contributes?
[Section 1.28.10](../paper/A-PULSO.md#12810-what-survives-truncation)
asks about an interior date. Here we bound the duration of
the agreement when the velocity has finite Fourier support
at the date itself.

This is a separate consequence by hand of an external
classification. The proof in §1 of the paper does not depend
on it. The research note *Where the Transfer Goes* suggested
looking at Kishimoto and Yoneda's results on an open interval.
Suppose a fixed finite set of keys suffices for a real,
mean-zero field throughout that interval.
Their [Theorem 1.4](https://arxiv.org/pdf/2110.08039#page=6)
shows that every such Euler motion is stationary and classifies
the fields. Their [Theorem 5.1](https://arxiv.org/pdf/2110.08039#page=22)
also treats viscosity. With unit viscosity and zero rotation
the field follows heat. We will apply the Euler classification
to a field frozen at one date of viscous motion.

## What the row equation forces

Use the real, mean-zero, divergence-free fields and unit viscosity
of §1.1.1. At an attained date $a$ on a coast suppose that

1. only finitely many Fourier coefficients of $u(a)$ are nonzero,
2. $B(u(a),u(a))=0$ at every output, and
3. some pair is active, meaning that the two orders together
   give a nonzero projected term as in §1.25.12.

Then some **absent** key $k$ satisfies
$$
 u_k(a)=u'_k(a)=0,\qquad u''_k(a)=B'_k(a)\ne0 .
$$
Here $B'$ differentiates $B(u(t),u(t))$. Take right derivatives
at launch. These derivatives exist by smoothness of the finite
datum and the row equation. At an interior date one can also
use the positive-time analyticity of §1.20.

## Freeze the field before classifying it

Keep the field at $a$ constant in time. Vanishing projected
nonlinearity makes this a stationary Euler solution. The
periodic field lifts to a finite sum of plane waves with the
reality and transversality conditions of
[Kishimoto and Yoneda, Theorem 1.4](https://arxiv.org/pdf/2110.08039#page=6).

Collinear support or a field normal to its frequency plane kills
every ordered transport. In the spatial Beltrami case there is
just one shell. On one shell all pairs at any output have the
same product rate, so the second assumption and §1.26.8 would
make every pair quiet.

This leaves Theorem 1.4(ii)(b). Write $n$ for a unit normal
to the plane and $JX=n\times X$. The in-plane velocity is
$v=J\nabla\psi$, with $\Delta\psi=-\lambda^2\psi$ and at least
two antipodal pairs of frequencies on the circle of radius
$\lambda$. The normalized scalar vorticity used there is
$-\lambda\psi$. Absorb that rescaling into their polynomial.
The normal velocity is
$$
 w=F(\psi)-\langle F(\psi)\rangle .
$$
The degree $d$ of $F$ must be at least two. A constant or linear
choice would leave the field on one shell.

Draw the convex hull of the frequencies of $\psi$. This is
also the polygon of the scalar vorticity. Take any edge
with endpoints $p,q$. The polygon contains zero in its
interior by antipodal symmetry and the two independent
directions. Choose a linear functional whose maximum on
the polygon is one, attained exactly along this edge.
Only $p,q$ on the frequency circle attain one. Thus only
these two keys can contribute to terms of $\psi^d$ where
the functional takes value $d$.

Kishimoto and Yoneda already use unequal heat rates in
their [proof of Theorem 5.1, Case A,
equation (5.8)](https://arxiv.org/pdf/2110.08039#page=25).
For example, $dp$ and $(d-1)p+q$ occur in the top power
$\psi^d$ and $|(d-1)p+q|^2<|dp|^2$. They use these differences
to rule out $d>1$ over the interval. We will see what happens
at the empty key $dp+q$.

## Put the motion back

At this one date the row equation gives $u'=\Delta u$.
Both $u$ and $u'$ are independent of the normal coordinate.
Thus in differentiating the normal component of the nonlinear
term we can use $-v\cdot\nabla w$. Projection has no effect
in that direction. We have
$$
 v'=-\lambda^2 v,\qquad
 w'=\Delta w=-\lambda^2\psi F'(\psi)+F''(\psi)|\nabla\psi|^2 .
$$
Since $v\cdot\nabla\psi=0$, this gives
$$
 n\cdot B'=-F''(\psi)J\nabla\psi\cdot\nabla|\nabla\psi|^2 .
$$
We differentiated the spatial polynomial to compute a
Laplacian. The polynomial relation need not hold at later dates.

Tilt the functional slightly toward $p$. The list is finite,
so we can put $p$ first and $q$ second with both values
positive. The two keys are nonparallel.

In the cubic
$J\nabla\psi\cdot\nabla|\nabla\psi|^2$ the all-$p$ term vanishes.
The next highest possible sum is $2p+q$. Only the permutations
of these three keys contribute. Putting $q$ in the first slot
gives $-2(Jp\cdot q)\lambda^2\psi_p^2\psi_q$. Each of the
other two choices gives $(Jp\cdot q)(p\cdot q)\psi_p^2\psi_q$.
The coefficient is therefore
$$
 2(Jp\cdot q)(p\cdot q-\lambda^2)\psi_p^2\psi_q\ne0 .
$$

Multiply by the leading term of $-F''(\psi)$.
At $k=dp+q$ the coefficient above is multiplied by
$-d(d-1)F_d\psi_p^{d-2}\ne0$. All other choices are lower
in the chosen order. The label lies strictly above $dp$,
hence outside the support of the entire snapshot. At that
label $u'=0$, so differentiating the row equation gives the
asserted $u''_k=B'_k$. Tilting toward $q$ instead gives the
same conclusion at $p+dq$. Thus either orientation of every
edge supplies a key.

Take $\psi=\cos x+\cos y$, $F(z)=z^2$ and $n=e_3$.
The row $(2,1,0)$ starts at $h^2e_3/4+o(h^2)$.
Run `python3 examples/triads.py` to
[compute the convolution](../examples/triads.py) in both
orders at every possible output. This gives a launch.
Whether such a cancellation can occur **inside** a coast
remains open here.

## What the interval theorem buys

Under the finite support hypothesis of Theorem 5.1, heat
evolution would make every pair quiet by §1.30.2.

On an open coast with some active pair there must therefore
be infinitely many analytic rows that are not identically
zero. Pick any $N+1$ of these. On each compact interior
interval the union of their zero sets is finite. Every date
with at most $N$ occupied rows belongs to that union,
even if the names of those rows can change.
