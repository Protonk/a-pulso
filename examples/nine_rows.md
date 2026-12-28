# When are two tables two launches?

Run these from the root with the Python standard library.

~~~sh
python3 -B examples/nine_rows.py
python3 -B examples/restore_products.py
~~~

Fix the cosine wind of §1.19 and launch on $-4,\ldots,4$.
The observations are consecutive right derivatives of the marked
effect at zero, including the value. Thirty determine all the products
below. Twenty-nine can miss even the squared size of the initial centre.

[LaunchProducts](../APulso/LaunchProducts.lean) identifies the linear
measurements at every finite width with the derivatives of actual
coasts. [ProductRecovery](../APulso/ProductRecovery.lean) gives the
criterion for ambiguity and a sufficient condition for stable recovery.
The two specific counts here use the finite arithmetic below and the
accompanying argument. They have not been replayed in Lean.

## What a launch supplies

Rotate $r_j=(-i)^{|j|}c_j$. Let $S$ contain the centre and the four sums
$r_{-j}+r_j$ in order. Let $W$ contain the four left entries $r_{-j}$.
Any nine complex numbers in these slots are admissible. For example,
the right entry at distance $j$ is $S_j-W_j$ in the rotated coordinates.

Regard each number as a column of two real components. The table is

$$
G=S^\mathsf{T}[S\mid W].
$$

Its first block is symmetric. This leaves 35 formal entries, indexed by
the pairs in [contact.py](contact.py). Let $H$ be the 35 by 35 integer
matrix produced there. The recurrence never cuts off a row that can
contribute. The first $N$ rows of $H$ give the $N$ observations.

A launch gives a table of rank at most two. A difference gives rank at
most four. This constraint couples entries even when all measurements
are linear in them. Recovering the table still leaves, for instance, a
common rotation or reflection of all nine columns undetected.

## Thirty suffice

The determinant of $H$ is 95 modulo 101. Use the final five columns of
$H^{-1}$ as a basis of the kernel of the first thirty rows. Write the
corresponding table as $K(x)$ for five coefficients $x$.

There are $\binom95=126$ maximal minors. Each is a homogeneous quintic
in five variables, a space of dimension $\binom94=126$. Evaluate the
minors on all nonnegative integer quintuples summing to five. In the
order of [nine_rows.py](nine_rows.py) the determinant of this evaluation
matrix is 16 modulo 101. All denominators are units there. Consequently
these minors span the quintics over the rationals and over the reals.
In particular their simultaneous vanishing forces $x_i^5=0$ for every
$i$. Only the zero table of this kernel can be a difference of launches.

## Twenty-nine can fail

One more withheld reading gives a six-dimensional kernel. Orthogonalize
its basis over the rationals and divide each resulting vector by its
largest absolute entry. Write the resulting tables as $K_0,\ldots,K_5$.
Set $G=K_0+\sum_{i=1}^5 x_i K_i$. Look for a left null vector
$y=(1,y_1,\ldots,y_4)$ by solving nine equations $F(x,y)=y^\mathsf{T}G=0$.

A floating-point search supplied a centre for a box. All following
bounds use fractions. Freeze the derivative $J$ of $F$ at the centre
and iterate $z\mapsto z-J^{-1}F(z)$ on the closed box of radius
$\rho=10^{-8}$ in the maximum norm. The linear term in the displacement
vanishes. The remaining quadratic term before multiplication by $J^{-1}$
contains at most twenty products per component with coefficients bounded
by one. For $B=20\|J^{-1}\|_\infty$ using maximum absolute row sum, the
script checks that the centre correction plus $B\rho^2$ is below $\rho$
and $2B\rho<1$. Hence the box contains a root.

Each entry of $G$ moves by at most $5\rho$. The script bounds the change
of an order-$k$ determinant by $k!\,k\,(5\rho) M^{k-1}$ where $M$ bounds
the entries throughout the box. This follows by changing one factor at
a time in each term. The centre entry stays negative. On indices 1
through 4 of the symmetric block the leading determinants have signs
$-,+,+,+$. Thus elimination has two negative and two positive pivots.
The null vector limits the entire rectangular rank to four.

Write the first block as $U^\mathsf{T}U-V^\mathsf{T}V$ with two rows
each, using its two positive and two negative directions. Its range
is the span of all four rows of $U,V$ viewed as columns. The remaining
columns of $G$ lie in that same range, so choose $P,Q$ with those columns
equal to $U^\mathsf{T}P-V^\mathsf{T}Q$. Now $(U,P)$ and $(V,Q)$ are two
launches. Their difference of tables is $G$. The first 29 readings
agree while the initial centre squares differ. The thirtieth must
separate them by the preceding test.

## Using the missing readings as unknowns

Given the first thirty readings, fill the other five with variables
$z$. Apply $H^{-1}$ and unpack a table $A(z)$. If the data are from
one launch, there is a true completion $x$ for which all three-row
minors of order three vanish. Each equation is at most cubic in $z$.

[restore_products.py](restore_products.py) tries a short elimination.
Treat the monomials as separate unknowns and look for equations involving
only the five linear terms and the constant. It tries order-two minors
first for a table of rank one. It checks the returned table against all
thirty readings and its rank bound. On the supplied two-direction
example all 35 products are recovered, including the initial centre
square 5. The solver assumes realizable data. It can report an
inconclusive elimination and does not certify arbitrary input as physical.

There is a finite fallback in principle. Take the span of the order-three
minors multiplied by all monomials of degree at most two. Every element
vanishes at $x$. This span contains every maximal minor of
$A(z)-A(x)=K(z-x)$. Indeed expand in columns. Terms taking three or more
columns from $A(x)$ vanish, and each remaining term can be expanded along
three columns from $A(z)$. By the quintic test the span therefore contains
$(z_i-x_i)^5$ for each $i$. Intersect with polynomials in $z_i$ alone by
linear elimination. The monic greatest common divisor of a basis is
$(z_i-x_i)^r$ for some $1\le r\le5$, so its next coefficient gives
$-r x_i$. This argument also covers a launch with zero table.

The bound in §1.19 concerns errors in the observations as supplied.
It gives no accuracy guarantee for estimating a derivative of order 29
from a finite movie. The short solver uses exact inputs.
