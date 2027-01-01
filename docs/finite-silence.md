# An empty row after a cancellation

Can **every** output of the nonlinearity vanish at a date
of unforced motion, even though some input pair contributes?
Yes at launch. At a positive attained date the answer is **no**
if only finitely many rows are occupied at that one date. In fact
finite support and vanishing of every nonlinear output there
force heat evolution on the whole coast, including its past.

[Section 1.28.10](../paper/A-PULSO.md#12810-what-survives-truncation)
looks for an empty row at launch. Sections 1.28.11–14 exclude
a past for a particular family of launches. To pass from that
family to all finite supports we use an external classification.
The research note *Where the Transfer Goes* suggested
looking at Kishimoto and Yoneda's results on an open interval.
Suppose a fixed finite set of keys suffices for a real,
mean-zero field throughout that interval.
Their [Theorem 1.4](https://arxiv.org/pdf/2110.08039v1#page=6)
shows that every such Euler motion is stationary and classifies
the fields. Their [Theorem 5.1](https://arxiv.org/pdf/2110.08039v1#page=22)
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
[Kishimoto and Yoneda, Theorem 1.4](https://arxiv.org/pdf/2110.08039v1#page=6).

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

## The two products at an empty key

Write $\ell$ for the functional just chosen. All occupied keys have
$\ell\le d$. The output $k=dp+q$ has $\ell(k)=d+1$, so $u_k=0$.
Which ordered products can reach it?

All frequencies here lie in the plane. A normal velocity cannot
transport a row in that plane. A transporting key must therefore
come from $\psi$, where $\ell\le1$. Equality is necessary since
the transported key has $\ell\le d$. This leaves exactly two choices.

| Transporter | Transported key | Product rate |
| --- | --- | --- |
| $p$ | $(d-1)p+q$ | $\rho_p=\lambda^2+\lvert(d-1)p+q\rvert^2$ |
| $q$ | $dp$ | $\rho_q=\lambda^2+\lvert dp\rvert^2$ |

Both transported rows are normal since $d>1$. Thus projection
at $k$ preserves them. Write $F_d$ for the leading coefficient of
$F$. At level $d$ only the degree $d$ term can contribute, and
only $p,q$ can supply its factors. The normal coefficients at the
two transported keys are $dF_d\psi_p^{d-1}\psi_q$ and
$F_d\psi_p^d$. For the first there are $d$ positions for $q$.
For the second every position holds $p$.

The two contributions to $B_k$ are therefore $X$ and $-X$, with
$$
 X=d(Jp\cdot q)F_d\psi_p^d\psi_q\,n\ne0.
$$
Indeed $v_p=iJp\,\psi_p$ and $Jq\cdot p=-Jp\cdot q$.
The endpoints of an edge cannot be antipodal since zero is
interior. Their equal lengths and distinctness now exclude
parallelism.

The cancellation is already in [Kishimoto and Yoneda, proof of
Lemma 3.3, p. 13](https://arxiv.org/pdf/2110.08039v1#page=13).
Take the first pair of adjacent coefficients along their dilated
edge. They use all those relations to recover the top power.
They also use the difference of the squared lengths of these
keys in [the proof of Theorem 5.1, Case A, at (5.8)](https://arxiv.org/pdf/2110.08039v1#page=25)
to exclude a higher power over an interval of viscous motion.

## Put the motion back

At this date $u'=\Delta u$ at **every** key. By (24) with $m=1$,
each ordered term in the full derivative is its value multiplied
by minus its product rate. In particular every other term still
contributes zero to this derivative. The two-product description
need hold only at the chosen date. We get
$$
 B'_k=-\rho_p X-\rho_q(-X)
      =(d-1)\lvert p-q\rvert^2 X\ne0 .
$$
The last equality expands the squares using $\lvert p\rvert=\lvert q\rvert$.
Since $u_k=B_k=0$, the row equation gives $u'_k=0$ and
$u''_k=B'_k$. Interchanging the endpoints gives a second key
$p+dq$. The argument works for either orientation of every edge.

### What the library proves

The [full derivative](../APulso/ZeroInput.lean) sums the two
differentiated convolutions before using the support restriction.
[Two ordered terms](../APulso/ZeroInputCoast.lean) suffice at any
attained date. In the [geometry](../APulso/EmptyEdge.lean) the
index in `incoming` is the transported key. For example the first
line of the table uses `incoming u k (k-p)`.

[EmptyEdge.second_derivative](../APulso/EmptyRow.lean) applies this
on the actual unforced motion. Supply the supporting functional,
the bounds on occupied and transporting keys, the equal lengths
and one active ordered term, together with vanishing of the full
nonlinearity. The classification and the polynomial calculation
supplying these data above remain hand arguments.

## Check the coefficient in physical space

Both $u$ and $u'$ are independent of the normal coordinate
at the chosen date. To differentiate the normal component
of the nonlinear term we can use $-v\cdot\nabla w$. Projection has no effect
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

To reach $dp+q$ again requires $d$ copies of $p$ and one of $q$.
The all-$p$ cubic vanishes. In the cubic at $2p+q$, putting
$q$ in the first slot gives $-2(Jp\cdot q)\lambda^2\psi_p^2\psi_q$.
Each of the other two positions gives
$(Jp\cdot q)(p\cdot q)\psi_p^2\psi_q$. Multiply their sum by
$-d(d-1)F_d\psi_p^{d-2}$. Since $2(\lambda^2-p\cdot q)=|p-q|^2$,
we recover the same coefficient, including its sign.

## A launch

Take $\psi=\cos x+\cos y$, $F(z)=z^2$ and $n=e_3$.
For $p=(1,0,0)$ and $q=(0,1,0)$ the contributions at $(2,1,0)$
are $e_3/4$ and $-e_3/4$, at rates three and five. Their sum
vanishes. Their derivative is $(-3+5)e_3/4=e_3/2$.
The velocity there starts at $h^2e_3/4+o(h^2)$.
In the [lab checkout](../paper/README.md#older-calculations), run
`python3 examples/triads.py` to
[compute the full convolution](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/triads.py) and check
the two contributions for all eight directed edges. This gives a launch.
The quadratic start alone would allow an analytic double zero
inside the coast. We need more than the two products at this key.

## A single interior date

Suppose the three conditions above hold at a positive attained date.
Apply Theorem 1.4 to the frozen Euler field as above. We have obtained
precisely the family excluded by
[§§1.28.11–14](../paper/A-PULSO.md#12811-can-this-be-the-middle-of-a-coast).
The coast up to this date would supply the forbidden past.

Here is what turns the single empty row into a contradiction. An
Opus 5.6 reader proposed following **all** the keys on one edge to
arbitrary derivative order. Remove the common multiplier $K$
of §1.28.12 and the powers of the two endpoint amplitudes from
each term at level $d+j$. Divide the resulting polynomial by
$(1+X)^{d-2}$. At order $j+1$ the quotient takes the value
$-(Jp\cdot q)^j(j+1)!$ at $X=-1$. Reading the coefficient of
$z^{d-2}$ after $X=z-1$ keeps the estimate even when the removed
factor vanishes at that point. The factorial pays for the Taylor
denominator. Following only $(d+j-1)p+q$ would miss it.

For the opposite bound we can work directly on the common time
disc of §1.20. Each shift in the normal equation lowers the
required level by at most one. Shrink the radius in equal steps
and use Cauchy's derivative estimate each time. This gives the
factor $(L/h)^h$ in §1.28.14, smaller than every geometric rate.
We use finiteness at the chosen date to obtain the polynomial.
The rows of the normal velocity on either side may be infinite
in number.

Thus every pair at a finite interior cancellation is quiet.
Multiplying each occupied coefficient by $e^{-(t-a)|k|^2}$
scales the two orders of each pair equally. The sum is finite
even backwards, so it gives a heat solution of the unforced
equation for every real $t$. It agrees with the original coast
at $a$ and just afterwards by uniqueness. Analyticity of each
row on the common interior and continuity at launch give
agreement throughout. The same conclusion holds for the zero field.

The [polynomial calculation](../APulso/EdgeIteration.lean) includes
the alternating sum with its vanishing factor restored. The
[disc estimate](../APulso/EdgeDisc.lean) allows any set of row
indices. [Control.no_edge](../APulso/EdgeObstruction.lean) proves
the two bounds incompatible. The reduction to the scalar equation,
the common disc for its solutions and the identification of the
actual derivatives with the polynomial coefficients are supplied
by hand.
In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/edge_derivatives.py` for an
[exact check](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/edge_derivatives.py) against the differentiated
row equations, including a shell with twelve keys.

## What the interval theorem buys

Under the finite support hypothesis of Theorem 5.1, heat
evolution would make every pair quiet by §1.30.2.

On an open coast with some active pair there must therefore
be infinitely many analytic rows that are not identically
zero. Pick any $N+1$ of these. On each compact interior
interval the union of their zero sets is finite. Every date
with at most $N$ occupied rows belongs to that union,
even if the names of those rows can change.
