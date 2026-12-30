# How many tables fit one record?

Fix the wind, the eleven launch rows and **one** list of 37 readings
from [the marked neighbour](eleven_rows.md). Count from order zero.

* There are at most two product tables for that list.
* If there are two, they differ in all 50 formal entries other than
  the first reading itself. Knowing any one of those entries along
  with the record selects the table.
* If the record admits both an empty centre and an occupied one,
  it fixes the occupied centre's squared size and the **signed**
  occupied-minus-empty difference on reading 38. The two examples
  with opposite signs in [eleven rows](eleven_rows.md) therefore
  belong to different records.
* Choose any two distinct measurements from the 50 entries and
  the next derivative. Take their differences across the two tables.
  Their ratio identifies the entire table difference up to scale,
  even across different records.

These are statements about products. Multiple complex launches can
give the same table. The record need not select which table actually
occurred. A ratio needs both differences, which observing just one
history does not supply.

The finite calculations and the passage from modular polynomials to
a permutation action below are **outside Lean**. The kernel checks the
[table argument](../APulso/OneRecord.lean), the [incidence test](../APulso/RecordLines.lean),
the [integer restrictions given the cycle lengths](../APulso/OrbitSizes.lean)
including [the orbit bound](../APulso/OneOrbit.lean), and the
[consequences for extra readings](../APulso/ExtraReading.lean).
The paper states the hypotheses of those implications in §§1.19.31–36.

## Reproduce

Use Python 3 with NumPy and a C compiler with FLINT 3. The small C
program calls FLINT's distinct-degree factorization. Build it outside
the checkout. With FLINT on the compiler's search path, run from the root

~~~sh
python3 -B examples/three_tables.py
python3 -B examples/empty_centre.py 5
python3 -B examples/vanishing_minors.py --centre
python3 -B examples/vanishing_minors.py --quartic
python3 -B examples/vanishing_minors.py 5
out=$(mktemp -d)
cc -O3 examples/factor_degrees.c -o "$out/degrees" -lflint
python3 -B examples/one_record.py "$out/degrees"
~~~

If FLINT is installed under a separate prefix, add
`-I"$PREFIX/include" -L"$PREFIX/lib" -Wl,-rpath,"$PREFIX/lib"` to
the compiler command. The last script works on four primes in succession.
It needs several gigabytes of memory. Run with assertions enabled.
The calculation uses integer residues and a conventional NumPy BLAS
with binary32 and binary64 accumulation, with no reduced precision mode.

## What would a third table have to do?

Write $H=H_{37}$. The difference $G$ of two tables on this record is
in $\ker H$, has a symmetric first block and has rank at most four.
The centre and quartic tests in [vanishing_minors.py](vanishing_minors.py)
give two facts, valid over the complex numbers as well.

1. If $G_{00}=0$ then $G=0$. Use the same calculation as for 38
   readings, replacing the last row by this entry. The counts of
   surviving monomials are unchanged.
2. Every nonzero such $G$ has rank four. In the 14 free coordinates
   left by $H$, the 4,950 minors of order four span all 2,380 quartics
   modulo 101, hence over the rationals.

For every nonzero difference use its representative $G/G_{00}$.
Let $Y$ be the set of all complex matrices with symmetric first
block satisfying $HG=0$, $G_{00}=1$ and the quintics (vanishing of
every minor of order five).
The two actual launches constructed by the box test give at least
one point. The set may include matrices that cannot arise from
any real pair.

Suppose three distinct tables $A,B,E$ fit the record. If they line up,
$A=tB+(1-t)E$ with $t\ne 0,1$. On an invertible four-row square of
$B-E$ write $B-E=UV$ through the two real components of each launch,
putting the minus sign in $U$. On the same square
$A=U\,\mathrm{diag}(t,t,t-1,t-1)V$ is invertible. A launch has rank
at most two. This is [the first exclusion](../APulso/ThreeTables.lean).

Otherwise $A-E,B-E,A-B$ have three distinct representatives in $Y$.
They lie on one line since the third difference is the first minus
the second. We will rule out even a single such line in $Y$.

## Count the directions without finding them individually

Use [one_record.py](one_record.py). At each prime solve the 37
equations, keeping $x_0=G_{00}$ and 13 other free coordinates.
Apply the triangular change of variables shown in the script. Use
the [same multiplication relations](eleven_rows.md#eleven-rows-38-readings)
as before. This time keep every $x_0 b$ at the front of the new list.

| Degree | Temporary list | Commuting pairs | Survive |
|---:|---:|---|---:|
| 5 | 8,568 | use the quintics | 6,126 |
| 6 | 12,359 | (13,12), (13,11) | 10,963 |
| 7 | 16,891 | (13,12), (13,11) | 14,981 |
| 8 | 18,999 | (13,12) | 16,745 |
| 9 | 18,509 | (13,12) | 16,745 |

At degree nine the survivors are exactly $x_0 B_8$. Thus multiplying
the monomials in $B_8$ by $x_1$ and reducing gives a square matrix $M$
of order $n=16745$. Each row is an expression for one product. At a
point $x\in Y$, where $x_0=1$, the column $v(x)$ of evaluations satisfies
$$
                         Mv(x)=x_1v(x).
$$
The first 14 entries of $v(x)$ are $1,x_1,\ldots,x_{13}$.

**Why does a matrix over the rationals exist?** Lift each elimination
using a pivot square with determinant prime to the working prime $p$.
For the pivot columns there is such a square among the original
relations. Solve that subsystem over the rationals, leaving all other
columns free. The denominators are prime to $p$. The expressions reduce
to those computed, since the chosen rows span the same space modulo
$p$ as the rows used by the elimination. Discarded relations could
shorten the list. Every retained expression holds on every solution.
The same reasoning applies to relations obtained by multiplying earlier
expressions or subtracting the two orders of multiplication. The lookup
of a monomial's tail is an identity of monomials. A zero modulo $p$
in a coefficient does not authorize dropping its rational term.

This constructs a rational lift for each prime. The lifts may differ.
We only need the displayed eigenvector equation and reduction to the
calculated matrix at that prime.

**How is the characteristic polynomial checked?** [The calculation](characteristic.py)
builds a basis in blocks of 197 columns, consecutively multiplying by $M$.
An invertible basis matrix puts $M$ in block companion form. Compute
$2n$ scalar terms $s_j$ by applying the transpose in this basis and
pairing with a fixed vector. A recurrence search proposes a monic
polynomial $f$ of degree $n$. Direct convolution checks
$$
       f(T)\sum_{j\ge0} s_j T^{-1-j}=g(T)+O(T^{-n-1}),
       \qquad \gcd(f,g)=1 .
$$
Only the first $2n$ terms enter this check. The characteristic polynomial
$F$ satisfies the same relation with some numerator $G$ by
Cayley–Hamilton. Hence $fG-Fg$ is a polynomial with only negative powers.
It vanishes and $f$ divides $F$. Both are monic of the same degree.
A random choice of starting vectors can fail to supply a certificate.

For the large products use centred residues. In binary32 the magnitude
of each partial sum is at most $16745\cdot30^2$, below $2^{24}$ even
with an extra residue added. The uncentred products use binary64 as
in the minor test. The small integer convolutions and elimination
panels fit in signed 32 bits. We rely on FLINT for squarefreeness
and the degrees of the irreducible factors. The helper also checks
that the distinct-degree blocks multiply back to the original polynomial.

## Four reductions

All four characteristic polynomials reduce to squarefree polynomials.
Here are the factor degrees with repetitions.

| Prime | Degrees |
|---:|---|
| 43 | 2, 43, 51, 54, 55, 297, 793, 1034, 1828, 2375, 3320, 6893 |
| 53 | 1, 11, 38, 49, 482, 1252, 3152, 3598, 3728, 4434 |
| 59 | 1, 1, 5, 6, 13, 98, 170, 412, 1665, 3791, 10583 |
| 61 | 1, 1, 5, 7, 18, 39, 154, 735, 1080, 5131, 9574 |

Fix any one lift. Its characteristic polynomial is squarefree in
characteristic zero. Each eigenvalue determines its eigenvector
uniquely once its first entry is one. Thus the points of $Y$ inject
into the roots. All their coordinates are algebraic, since we can
solve the linear equations for the vector over the field of the root.
The injection commutes with every automorphism over the rationals.

A subset preserved by all these automorphisms gives a monic rational
factor by taking the product over its images. The lift has coefficients
integral at $p$, so its monic factors do too, by Gauss's lemma over
$\mathbb Z_{(p)}$. Their degrees survive reduction. The subset size is
therefore a sum of some of the degrees in **each** row. The only common
sums are 0 and 16,745. Apply this to the orbit of
the point supplied by the launch box. This rules out the empty case.
Its orbit exhausts both $Y$ and the roots. In particular the group acts
transitively on $Y$.

We will use a permutation of $Y$ with the first row's cycle lengths.
Here is why one exists. Reduce all the roots $r_i$ of the lift at 43
together at a prime above 43 in the splitting field. They remain
distinct, since the discriminant is a unit. Taking 43rd powers permutes
the reduced roots in the indicated cycles. This permutation lifts to
an automorphism over the rationals. To see it directly, form the
polynomial
$$
  \prod_{\tau\in\mathrm{Gal}}\left(T-\sum_i Z_i\,\tau(r_i)\right)
$$
with independent indeterminates $Z_i$ and the full Galois group of
the splitting field. Its coefficients are rational and integral at
43. After reduction the coefficient-wise 43rd power on constants
fixes the polynomial. Thus it sends the identity factor to another
factor. Comparing the coefficients of every $Z_i$ gives one common
$\tau$ inducing the desired permutation. Raise this permutation to the
least common multiple of the other lengths. None is divisible by 43.
We obtain a single cycle on a set $B$ of 43 points fixing all others.

## Why the third direction cannot exist

A line through two points of $Y$ lies in the affine linear constraints.
As $Y$ is finite, at least one quintic is nonzero somewhere on that
line. Thus it carries at most five points of $Y$.

Suppose such a line contains a fixed point, a moved point and a third.
If the third is fixed, the cycle preserves the line through the two
fixed points. If it moves, a power taking the first moved point to
the third preserves the line through the fixed point and the third.
In either case a nontrivial power preserves the line, forcing all
43 moved points onto it. Hence a line carrying three or more points
of $Y$ stays entirely inside $B$ or entirely outside.

Mark membership in $B$ after every automorphism. The marks partition
$Y$ into classes of equal size by transitivity. The identity mark
makes $B$ a union of classes. Their common size divides both 43 and
16,745, hence is one. Any two points on a line with a third would
have identical marks because automorphisms preserve collinearity.
This is impossible.

## What one extra observation can decide

The $n$ columns $v(x)$ now form a basis. They are eigenvectors for
distinct eigenvalues of one matrix of order $n$. In particular the
first 14 rows of their evaluation matrix are independent. So the
normalized points span the whole 14-dimensional kernel of $H$.

Take a rational linear form $L$ independent of the 37 rows. It cannot
vanish identically on the kernel. It cannot vanish on even one point
of $Y$, since all automorphisms preserve its zeros. Thus adding $L$ to
the record gives, for some $d_L>0$ and every launch difference $G$,
$$
               d_L \|G\|\le \max(\|HG\|,|L(G)|).
$$
This is the compactness argument for the 38th reading. No numerical
conditioning constant is claimed.

Take two rational linear forms $L,M$ independent modulo the row span
of $H$. Their ratio $L/M$ cannot be constant on $Y$, since the points
span. All classes of equal ratio have the same size, since automorphisms
preserve equality of ratios. If a class contains a fixed point and a
moved point it contains all of $B$. The **original** permutation at 43
takes $B$ to itself, so it preserves this class too. The class size is
therefore 43 plus a sum of some other cycle lengths in the first row.
The only such number dividing 16,745 is 16,745 itself. That would give
a constant ratio. Thus every class stays on one side of $B$. Each then
has size one by the same divisibility argument. This proves that the
ratio determines the normalized difference.

To test actual entries, restrict them to the 14 free coordinates
modulo 43. The entry $(0,6)$ is the initial reading. For each of the
50 others and the next derivative, divide the resulting vector by
its first nonzero coefficient. The script finds 51 distinct vectors.
Nonvanishing of the relevant two by two minors modulo 43 proves
pairwise independence modulo the rows of $H$ over the rationals.

The same argument applies to every rational homogeneous polynomial
of degree at most four that is nonzero somewhere on $\ker H$.
The list $B_8$ begins with $x_0^4$ times **all** quartics. Multiply a
lower-degree polynomial by a power of $x_0$ to bring it to degree four.
Independence of the corresponding evaluation rows and transitivity
again exclude a zero on $Y$.

For instance every square minor of order two, three or four is nonzero
on every nonzero hidden difference. To check that each determinant
polynomial is nontrivial on the kernel, the script substitutes
$x_i=(i+1)^t$ for $0\le i<14$ and $t=1,2,3$ in the original free
coordinates modulo 43. Each minor survives at least one substitution.
These test matrices need only belong to the kernel. They need not
satisfy the quintics.

**Why rational?** A real $L$ fails to identify the table exactly
when $L(K)=0$ at some normalized difference $K$ of two distinct
launch tables on the same record. Thus the exceptional probes form
a finite union of hyperplanes, one per realizable direction. A
complex point alone cannot demonstrate a failure on real launches.

Pick an actual ambiguous pair with normalized difference $K$.
For any entry $i$ other than $(0,0)$ and $(0,6)$,
the real probe $G\mapsto G_i-K_iG_{00}$ misses this difference.
It is still independent of the original observations. Approximate
$K_i$ by rationals and the probe recovers the table with arbitrarily
poor conditioning on this pair. Even scaling each probe to norm one
leaves no common positive lower bound over all such rational choices.

## When do three tables first become impossible?

At 22 readings three tables are possible. The [rational example](three_tables.py)
uses $S_0=S_1=S_2=0$. There are 21 remaining products in a three
by eight rectangle with symmetric first square. The first three
readings vanish. Solve the next 19 homogeneous equations twice,
pinning $(P_{35},P_{44})$ to $(1,0)$ and $(0,1)$. Call the resulting
differences $D,E$ with square blocks $d,e$.

Choose three proposed left null vectors
$$
   r=(0,1,-1),\qquad s=(d r)\times(1,0,0),\qquad
   t=(e r)\times((e-d)s).
$$
They form a basis. Solve for the common offset $A$ from
$$
   r^\mathsf{T}A=0,\qquad
   s^\mathsf{T}A=-s^\mathsf{T}D,\qquad
   t^\mathsf{T}A=-t^\mathsf{T}E.
$$
The cross products enforce the three off-diagonal symmetry equalities
in this basis. For each of $A,A+D,A+E$ the script checks symmetry of
the front, the prescribed left null vector, and positive definiteness
on the span of the other two vectors. The front is therefore a positive
semidefinite matrix of rank two. Factor it as $S^\mathsf{T} S$. The
remaining columns are in its range since the same vector annihilates
them, so solve for the five columns of $W$.

All three launches have empty centres. They agree on 22 readings
and split three ways on the next one.

## A choice of signs on a single record

Run [three_at_31.py](three_at_31.py) from the root. It uses only
Python's standard library. Count the initial value as reading one.

~~~sh
python3 -B examples/three_at_31.py --empty
python3 -B examples/three_at_31.py
~~~

Write $C,A,B$ in the order of the [starting guesses](three_seeds.json).
The entries below are real centre amplitudes, rounded for display.
Each row is a separate experiment.

| Readings in common | $C$ | $A$ | $B$ | Next reading, least first |
| --- | ---: | ---: | ---: | --- |
| 30 | 0 | 1 | 1.273901 | $A,C,B$ |
| 31 | 1 | 1.016621 | 0.999917 | $A,C,B$ |

After 30 readings even fixing the empty comparison leaves both
signs possible. After 31 the second example still gives three
different tables. **The least count guaranteeing at most two
tables on every record lies between 32 and 37 inclusive.**
The second example leaves open whether an empty centre could
join two occupied ones that late.

### How to verify a triple

Each launch has 11 complex coordinates, stored as a real row
followed by an imaginary row. Set the imaginary parts of the
three centres to zero. For the longer record fix the first centre
at one. For the shorter record fix it at zero, make the first
launch's $S_1$ real and fix the second centre at one. These
choices leave $2N$ variables for $N$ equalities to the first
record in each of the other two launches. The code keeps the
pins as equations in the system of size 66.

Use invertible rational row operations on $H_N$ before forming
the equations $F=0$. Iterate with approximate inverses to find
a candidate $z$. Only the final box matters. In the sup norm put
$r=10^{-24}$, take a rational approximate inverse $R$ of $F'(z)$
and bound $\delta=\|I-RF'(z)\|$ by integer arithmetic as in
[empty_centre.py](empty_centre.py). Set $Q$ to four times the
largest absolute row sum of the reduced measurements. Each
entry of a table difference uses four real products, so its
quadratic contribution to $F$ on a step $h$ is bounded after
measurement by $Q\|h\|^2$. The script verifies
$$
 \|R\|\|F(z)\|+\delta r+\|R\|Qr^2 < r,\qquad
 \delta+2\|R\|Qr<1 .
$$
Thus $x\mapsto x-RF(x)$ is a contraction into the closed box.
The bound $\delta<1$ implies $R$ is invertible, so its fixed
point solves all the equations.

Put $M=\|z\|+r$. The six real front rows stay independent since
their determinant at $z$ exceeds $6!\,6rM^5$ in absolute value,
the error bound obtained by changing one factor at a time.
Return to the original next derivative row $\ell_N$. Its error
on **each** launch is at most $4rM\|\ell_N\|_1$. Separating
these intervals gives the ordering in the table.

### Can three disagreements belong to the same three launches?

There is a test even before looking at the common readings. From
the preceding examples take $G=A-C$ and $J=B-C$ with front squares
$g,j$. Stack the six real rows of the three fronts into $S$ in the
order $A,B,C$. Here $\det(g+j)=4(\det S)^2\ne0$. The only possible
common table is
$$
                    C=-2g(g+j)^{-1}J .
$$
This recovers all eleven columns. The [common table test](../APulso/CornerTest.lean)
requires each of $C,G+C,J+C$ to be a [launch table](../APulso/LineRecord.lean).
To match a *prescribed* record $r$, also check $H_N C=r$.

**Reverse all three comparisons** in the 31-reading example.
Each of $-G,-J,J-G$ still occurs between two launches with identical
readings, by exchanging them. But the formula now requires $-C$
at the common corner. Its centre square would be $-1$. No three
launches realize these oriented differences together, even if we
allow their common record to change.

## Two earlier rank tests

~~~sh
python3 -B examples/vanishing_minors.py --cubic 28
python3 -B examples/vanishing_minors.py --rank-three
~~~

These tests need NumPy. The second can use about 4 GB of memory.
They use all 51 linear coordinates and the [same elimination and lifting
argument](eleven_rows.md#eleven-rows-38-readings) as for 38 readings,
with prime 101. The minor expansion now adds at most 23 residues before
reduction. The finite spans are outside Lean.

* At 28 readings there are 23 free coordinates. The 3,300 minors
  of order three span all 2,300 cubics. Every nonzero difference
  has rank at least three. Hence [three tables on a line](../APulso/LineRank.lean)
  are impossible on a single record. When they do occur at some
  shorter length, [the segment](../APulso/LineRecord.lean) between
  them consists entirely of tables on that same record.
* At 31 readings there are 20 free coordinates. Reduce by the
  4,950 minors of order four, then commute multiplication by the
  indicated variables in the surviving lists.

| Degree | Starting list | Pairs used | Left |
| ---: | ---: | --- | ---: |
| 4 | 8,855 | minors | 4,895 |
| 5 | 11,236 | $(19,k)$ for $k=18,\ldots,14$ | 7,776 |
| 6 | 10,657 | $(19,k)$ for $k=18,17,16$ | 4,220 |
| 7 | 4,220 | $(19,18)$ | 0 |

Thus the quartics multiplied by cubics span all forms of degree
seven, over the rationals and hence over the complex numbers.
Every nonzero table with symmetric front killed by $H_{31}$ has
rank at least four, even over $\mathbb C$. This is exactly the
[hypothesis](../APulso/ComplexFour.lean) that makes the direction
of a disagreement determine the [unordered pair](../APulso/PairPlacement.lean)
on a specified record. There can still be several different pairs,
as in the 31-reading example. Both rank tests persist on adding
further readings.

## Keep every comparison and change the centre

Run `python3 -B examples/placements.py`. This example uses rational
launches and the standard library. It compares two triples. Use
the same imaginary rows in each, one per position. The real rows
are $xp+yq$ in the first triple and $yp+xq$ in the second. Take
$$
               (x,y)=(0,1),\ (3/4,5/4),\ (4/3,5/3).
$$
Since $y^2-x^2=1$, [exchanging the coefficients](../APulso/TriangleShift.lean)
adds the same rectangular part of $pp^{\mathsf T}-qq^{\mathsf T}$
to all three tables. All differences within a triple are preserved.

Here is how the script finds the rows. For $k=0,1,2,3$ impose
$S_i=0$ for $i<k$, $S_k=1$, then set the first $10-k$ derivatives
of the rotated row $r_{-1}$ to zero, counting its value. These
are eleven linear equations. Take the first two solutions as
$p,q$, the last two and the unit row at $S_5$ as the three
imaginary rows. These five rows are independent on the front.

All six launches give zero through reading nine. Reading ten
has three values, one per position. Reading eleven distinguishes
the corresponding members in the two triples. Yet on comparing
any two positions, [the difference of the two signed effects](../APulso/ProductHistory.lean)
is identical for **all times** across the two triples. The
initial centre squares are $(0,9/16,16/9)$ and $(1,25/16,25/9)$.
An observer of all the differences alone cannot even decide
whether the first centre was empty.

The span of the front rows has dimension five here. Every nonzero
complex linear combination of the two differences has rank at
least four. Indeed the coefficients of the three tables sum to
zero. If two are nonzero the two independent planar vectors and
the two corresponding imaginary rows give rank four. If all
three are nonzero the imaginary rows give rank three, and the
planar part survives since the three planar outer products are
linearly independent. This explains why a lower bound on ranks
in that span alone cannot force independence of all six rows.
The example makes no claim that the differences belong to
$\ker H_{31}$.

## One velocity increment for everyone

Run `python3 -B examples/common_kick.py` with the standard library.
The exchange above gives the same change of table at each label.
Here we also require the same change of velocity. Keep the wind
fixed. In the coordinates of §1.19.18, every addition of a list $w$
is a physical increment. Undo the rotations and restore the conjugate
coefficients to recover it.

**Keep each label's record.** Take one of the empty and unit pairs
$u,v$ certified by [the two boxes](empty_centre.py) at width five.
The script reruns the certificates. Set $w=v-u$ and compare
$$
             u+t\,i w \quad\longrightarrow\quad u+t\,i w+w .
$$
For every real $t$ the table changes by $P(v)-P(u)$. The mixed
product of $w$ with $i w$ vanishes entry by entry after symmetrizing.
Thus the 37 readings at each label survive. Reading 38 changes by
the same nonzero amount at every label. Either sign is possible,
using different certified pairs. Centre squares change from $t^2$
to $1+t^2$.

The script uses existence of the pairs, without rounding their
coefficients. The [family construction](../APulso/KickFamily.lean)
and the [passage to all future comparisons](../APulso/KickWitness.lean)
are in Lean. Even observing every pairwise difference forever cannot
lower the [38-reading threshold](eleven_rows.md) for deciding whether
the centre at label zero was empty. Other labels can have different
records.

**Keep one record for all six launches.** Use the four real rows
from [the preceding construction](placements.py), in order. Each
row alone gives ten zeros and a positive eleventh reading. Rescale
each by the positive square root of the ratio of the first row's
eleventh reading to its own. Call the resulting real rows $P,Q,R,S$.
Only rational factors enter their product tables.

For $Z=Q,R,S$ add the real increment $P-Q$ to $Q+iZ$, obtaining
$P+iZ$. Real and imaginary parts contribute separately to every
table. Each table therefore gives the same eleven readings. All
three centres change from empty to unit. Reading twelve takes six
distinct values, and the table shift is independent of $Z$. The
script checks these statements over the rationals.

How long can such agreement last? Three distinct starting tables
on one record, with a single kick preserving their table differences
and that record, [force a nonzero invisible table of rank at most
two](../APulso/SharedKick.lean) if the kick changes a centre square.
The [28-reading test](#two-earlier-rank-tests) rules this out.
Thus the longest shared record has length **at least 11 and at most
27** at width five under these conditions. The length bounds use
finite computations outside Lean. The same bounds hold if we only require
the differences of the signed effects to be preserved on any
positive interval starting at launch.

Indeed let $d$ be the difference of two starting lists. The change
$C$ in their table difference under the common kick satisfies
$2C=P(d+w)-P(d-w)$. Unchanged comparisons give $H_{38} C=0$ by
right differentiation, however short the interval. The
[38-reading test](eleven_rows.md#eleven-rows-38-readings) then
forces $C=0$. This [implication](../APulso/KickWindow.lean)
uses 38 readings of a **difference**. The bound of 27 concerns
the length of a shared **absolute** record.
