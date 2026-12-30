# How far does a shared value reach?

Two numbers at different frequencies may agree just once.
In [§1.22.5](../paper/A-PULSO.md#1225-an-agreement-that-undoes-itself)
two such numbers cancel, then their rates differ. Here the same
product occurs in two equations, with opposite signs, throughout
the motion. How much can we recover without knowing that product?

This is a hand calculation for the unforced shear. We give an exact
order of differentiation for each starting line. The order can be
infinite even when every row on that line is occupied and each
neighbor pair has a nonzero transfer.

## Keep the whole line

Use the velocity
$$
 u=2d\cos y\,e_x+V(x,y)e_z,\qquad d'=-d,\qquad
 V'=\Delta V-2d\cos y\,\partial_x V .
$$
These motions continue globally by
[§1.22.1](../paper/A-PULSO.md#1221-subtract-half-a-turn).
Fix a longitudinal frequency $K\ne0$ and a common nonzero shear
at the date in question. For $j\in\mathbb Z$ put
$$
 a_j=i^j\widehat V(K,j,0),\qquad q_j=K^2+j^2,\qquad D=Kd .
$$
The $a_j$ may be complex. Reality supplies the opposite longitudinal
line. We impose no reflection symmetry in $y$. As in
[§1.22.2](../paper/A-PULSO.md#1222-go-out-along-the-even-rows),
$$
 a'_j=-q_j a_j+D(a_{j-1}-a_{j+1}),\qquad D'=-D.       \tag{1}
$$
Every individual row has derivatives of all orders by repeated use
of (1), from the right at launch. We use no convergence of a Taylor
series.

Make a real table from the complex numbers on this line. Write
$$
 P^r_j=\Re(\overline{a_j}a_{j+r}),\qquad
 M_j=P^0_j=|a_j|^2,\qquad (Lx)_j=x_{j-1}-x_j .
$$
Thus $P^r$ is one diagonal of the Gram matrix of the vectors
$(\Re a_j,\Im a_j)$ in the real plane.

## One derivative gives one more diagonal

**Claim.** For two such motions at their comparison dates, with the
same $D\ne0$, these two requirements are equivalent for every $r\ge0$.

* The squared lengths at every $j$ agree through derivative $r$,
  including their values.
* The tables agree on $P^0,\ldots,P^r$.

Indeed,
$$
 \begin{aligned}
 M'_j&=-2q_j M_j+2D(LP^1)_j,\\
 (P^s_j)'&=-(q_j+q_{j+s})P^s_j+
 D\big((LP^{s+1})_j+P^{s-1}_j-P^{s-1}_{j+1}\big),\qquad s\ge1 .
 \end{aligned}                                                \tag{2}
$$
For example $P^1_j$ occurs in $M'_j$ and $M'_{j+1}$. This is
literally the same real product for every date on the interval.
The entries $M_j$ and $M_{j+1}$ themselves may agree or differ.

For $r\ge1$ the only term reaching the $r$th diagonal in $M^{(r)}$
is $2D^r L^r P^r$. To reach it we must increase the distance at
every differentiation. Differentiating a scalar factor spends a
step without increasing the distance. All other terms use only
shorter diagonals, with coefficients fixed by $K,j,D$ and the order.

Now suppose the shorter diagonals agree. Subtracting gives
$$
             \Delta M^{(r)}=2D^r L^r \Delta P^r .              \tag{3}
$$
Every diagonal tends to zero as $j\to+\infty$ by square summability.
On such sequences $L$ is injective, since a constant tending to zero
vanishes. It preserves this decay, so every power is injective.
Induction proves the claim. This use of the far end of the line
matters. An isolated finite stretch of differences leaves a free
constant.

In this shear the ordered transfers between consecutive vertical
rows are, up to sign and normalization, $D P^1_j$. Indeed the shear
advects the vertical part and the vertical part differentiates
neither field. Thus initial lengths and transfers through derivative
$r-1$ give the same table through distance $r$ for $r\ge1$. The
first equation in (2) supplies the length derivatives. Conversely
the two equations give the transfer derivatives from that table.

## When have we finished?

The full table determines the line up to one common orthogonal
map of the real plane. Send each vector to the corresponding one
in the other line. Equality of Gram matrices preserves the squared
norm of every finite linear combination, so the map on the span
is well defined and isometric. Extend it to the plane. In complex
notation the possibilities on the rotated $a_j$ are a common
phase, with or without conjugation. Both operations commute with
(1). In the original coefficients $c_j=i^{-j}a_j$, the reflected
choice reads $c_j\mapsto e^{i\theta}(-1)^j\overline{c_j}$.

For $p<q$ let
$$
 H_{pq}=\operatorname{span}_{\mathbb R}\{a_j:p<j<q\}.
$$
Take the span of the empty list to be zero. Mark the interval
$[p,q]$ when **both** $a_p$ and $a_q$ lie outside $H_{pq}$.
Let $R$ be the supremum of the marked distances $q-p$, zero
if there are none.

**The least order of squared-length derivatives at all rows
that determines this line up to a common orthogonal map is $R$.**
If $R=\infty$, all orders together suffice and no finite order
suffices. The comparison allows arbitrary fresh launches at the
given shear. It makes no demand for a prescribed past of a competitor.

For sufficiency, go in order of increasing distance. Beyond $R$ at
least one endpoint belongs to the span of the intervening vectors.
Express it as a real linear combination of them. The same coefficients
work in the other line, since the squared norm of the residual uses
only shorter products. Take the product with the far endpoint.
Its value is forced by shorter products too.

For necessity, take a marked interval. Fix all rows to the left of
$q$ and apply one orthogonal map to every row from $q$ on. Require
the map to fix $H_{pq}$ pointwise. If this is a line, reflect across
it. Both perpendicular components are nonzero, so their product
changes sign. If the span is zero, choose a rotation changing the
product of the two nonzero endpoints. In either case every product
at a shorter distance survives. A shorter pair crossing the division
has its left member strictly between $p$ and $q$. The changed
coefficients preserve all lengths and hence the required spatial
regularity. Supply their conjugates on the opposite longitudinal
line. This is a valid unforced launch. Equation (3) detects the first
disagreement at order $q-p$.

If all entries are real, only gaps between consecutive occupied
indices are marked. If every two neighboring vectors are independent,
no distance beyond two is marked. A long run of collinear vectors
can conceal a choice when vectors on **both** sides leave that line.

## No empty row is needed

Take $r\ge2$. Put $a_j=2^{-|j|}$ except at two labels. Compare
$$
 a_0=1+i,\qquad a_r=1+i\quad\text{with}\quad
 a_0=1+i,\qquad a_r=1-i .
$$
Every neighbor product $P^1_j$ is strictly positive in both launches.
Every squared length agrees. The sole differing product is between
$0$ and $r$, with values $2$ and $0$. Thus even all the ordered
transfers agree through order $r-2$. The first difference of the
squared lengths, in the indicated order of subtraction, is
$$
 \Delta M_j^{(r)}=
 \begin{cases}
 4D^r(-1)^{r-j}\binom rj,&0\le j\le r,\\
 0,&\text{otherwise}.
 \end{cases}
$$
It is supported on the entire interval. Its sum against any
polynomial in $j$ of degree below $r$ is zero by finite differences.

One single smooth launch can require unbounded orders. Start
with $2^{-|j|}$ and multiply the entries at the positive squares
by $1+i$. Every interval between consecutive positive squares
is marked. All its interior vectors are real, and each endpoint
leaves that real line.

The sign comparison in
[Martingale §12i.1](https://github.com/Protonk/Martingale/blob/main/paper/the-masters-tools.md#12i1-two-orientations)
has a useful counterpart here. Put $S_j=\Im(\overline{a_j}a_{j+1})$.
A common reflection reverses the signs of all these areas. Yet
$$
 S_j S_{j+1}=P^1_j P^1_{j+1}-M_{j+1} P^2_j .
$$
Expanding gives the identity. The second derivative supplies the
diagonal missing from this formula. A common choice of orientation
is unnecessary to obtain the product.

## If the entries must already have a past

The reflection at a marked interval was a fresh launch. If both
lines must have a [positive unforced past](positive-past.md), the
first derivative of the squared lengths and the lengths themselves
already suffice on just one tail. The other note proves this by
following the signs of the areas to arbitrarily high rows.

For a different trade between rows and derivatives see
[One row in four](one-row-in-four.md). For a common phase
requirement at one date see [Four triangles](four-triangles.md).
None of these calculations decides continuation of a general
three-dimensional motion.
