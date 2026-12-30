# Can the initial centre be empty?

The wind is fixed. The launch uses the rows $-m,\ldots,m$.
Watch the real product $D(t)=[c_0(t),-i e^{-t}c_{-1}(t)]$.
Read the value at zero, then successive right derivatives there.
Can two launches agree this far when one has $c_0(0)=0$ and
the other has $c_0(0)=1$?

| Width $m$ | Launch rows | Formal products | Equal readings possible with centres 0 and 1 | Readings sufficient for every product |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 3 | 5 | 4 | 5 |
| 2 | 5 | 12 | 11 | 12 |
| 3 | 7 | 22 | 21 | 22 |
| 4 | 9 | 35 | 29 | 30 |
| 5 | 11 | 51 | 37 | 38 |
| 6 | 13 | 70 | 45 | 57 |
| 7 | 15 | 92 | 53 | 79 |
| 8 | 17 | 117 | 61 | 104 |

For the first five widths the two columns differ by one. Even
deciding whether the centre is empty costs as many readings in the
worst case as recovering the whole table. At the last three widths we
have bounds. In particular we do not know if 46 suffice at width six.

**Which way do they part?** At width five there are examples with
either sign on reading 38, always subtracting the empty launch's reading
from the unit launch's. Within each pair the first 37 readings agree.
The two pairs have different records. The [fixed-record calculation](one_record.md)
shows that any one record admits at most two tables. If one has an empty
centre, the occupied alternative is unique even if its size is left free.

The two examples also cannot be joined by a continuous change of pairs
that preserves the two centre values and the 37 agreements. Such a
change would pass through a zero of the next difference, contrary to
recovery at 38. The [general
argument](../APulso/NextReading.lean) is §1.19.30. The fixed-record
calculation gives a separate test and requires additional computation.

Run from the root with assertions enabled. The last script uses NumPy
and needs about a gigabyte of working space. The others use the Python
standard library. Supply one or more widths to `empty_centre.py` to
restrict the run.

~~~sh
python3 -B examples/empty_centre.py
python3 -B examples/nine_rows.py
python3 -B examples/vanishing_minors.py 5 6 7 8
~~~

For the general tests in §§1.19.18–24 and §§1.19.29–30 see
[the Lean guide](../paper/README.md). It also separates the formal
and hand proofs about completions in §§1.19.25–28. The counts in
this table use additional finite calculations outside Lean. They concern
exact derivatives. They give no sampling or noise guarantee for video.

## What is being tested?

As in [nine rows](nine_rows.md), put $r_j=(-i)^{|j|}c_j(0)$.
Take $S$ to be the centre followed by the sums $r_{-j}+r_j$ and $W$
to consist of the $r_{-j}$ alone, for $1\le j\le m$. With two real
components per complex column the table is $P=S^\mathsf{T}[S\mid W]$.
All choices of the columns are allowed. [The recurrence](contact.py)
gives the integer matrix $H$ of consecutive readings on the formal
products. The first $N$ rows give $H_N$. [The formal calculation](../APulso/LaunchProducts.lean)
identifies these measurements at any width. [The continuation argument](../APulso/ProductHistory.lean)
carries an identified table to products of the centre and a rotated
row at two independently chosen dates.

Two launches agree for $N$ readings if the difference $G$ of their
tables is in $\ker H_N$. [Mixing the launches](../APulso/AbsentProduct.lean)
turns any example with $G_{00}\ne0$ into one with centre values
one and zero. The common record can change. The construction allows
arbitrary sizes in the other rows. In this form the [first row of
the difference](../APulso/UnitDifference.lean) gives the real part
of every coordinate of the unit launch. What remains must be a sum
of three products with signs $+,-,-$.

For an upper bound it suffices to rule out all nonzero elements of
$\ker H_N$ of rank at most four, by [the difference test](../APulso/ProductRecovery.lean).
An invertible $H$ always works at the full count. The script checks
its determinant modulo 101 at each width. [Four selected rows](../APulso/FourProductRows.lean)
explain the candidate $8m-2$ at widths $m\ge4$ when the corresponding
principal square is invertible. When it is singular,
[the same count of parameters](../APulso/ProductChart.lean)
still covers the possibilities. The count alone cannot decide
whether a kernel contains one of them.

For a more selective test write $G=[A\mid B]$, with $A$
the symmetric first block. Let $p,q$ count its positive and
negative eigenvalues and set $s=\operatorname{rank}G-\operatorname{rank}A$.
Sections 1.19.25–26 give two tests. An actual difference occurs
exactly when $p+s\le2$ and $q+s\le2$. A limit occurs exactly
when $p,q\le2$ and the rank of $G$ is at most four.
See the [completion test](../APulso/ProductCompletion.lean) and
[an unattainable limit](../APulso/ProductLimit.lean).
A kernel element of rank at most four would still have to pass
the appropriate sign test to defeat recovery.

At every positive width,
[the two outer rows](../APulso/OuterPair.lean) give a lower bound
of $5m$ readings for table recovery. For $m>1$ that pair has the
same centre on both sides. The boxes below go further by changing
the centre itself.

## Eleven rows, 38 readings

In [vanishing_minors.py](vanishing_minors.py) reduce $H_{38}$ modulo
101. Its 38 pivots leave 13 free coordinates $x$. Write the corresponding
table as $K(x)$ of size $6$ by $11$. If its rank is at most four then all
$6\binom{11}{5}=2772$ minors of order five vanish. There are 6188
degree-five monomials in 13 variables. The minors alone cannot span
them. Instead use a consequence of their vanishing that persists under
multiplication by any variable.

Work modulo the homogeneous ideal generated by the minors. Compute
their coefficients by expanding in the first row, starting at size
one. Eliminate columns of the coefficient matrix to write every quintic
as a combination of a list $B_5$ of 3746 monomials. This gives the
matrices $M_i$ taking a monomial of degree four to its product by $x_i$
on $B_5$. Each row encodes the image of one monomial.

To take another step, assume $B_{d-1},B_d$ span in their respective
degrees and the $M_i$ take the first list to the second. Each
$b\in B_d$ is $x_j w$ with $j$ the smallest index in $b$ and
$w\in B_{d-1}$. Start a temporary list of products $x_i b$ for
$i\le j$. It spans in degree $d+1$. Indeed, for $i>j$ first
use $M_i$ on $w$, then multiply the result by $x_j$. This works
by induction on $i$ since $j<i$. Call the resulting maps from
$B_d$ to the temporary list $T_i$.

For each $w\in B_{d-1}$ the two orders of multiplying it by
$x_i,x_j$ must agree. Thus the rows of
$$
                         M_i T_j-M_j T_i
$$
give relations on the temporary list. Eliminate again and compose the
$T_i$ with the reduction. Only a spanning list is needed. Extra relations
could shorten it but cannot invalidate the conclusion when it is empty.

| New degree | Temporary list | Pairs used, numbered from zero | Left |
| ---: | ---: | --- | ---: |
| 6 | 6233 | (12,11), (12,10) | 4837 |
| 7 | 5928 | (12,11), (12,10) | 4018 |
| 8 | 4018 | (12,11) | 1764 |
| 9 | 1764 | (12,11) | 0 |

Only six maps need to be stored. Besides the three indices in the pairs,
the recursion needs the possible leading indices $0,1,2$. The script
checks this condition and looks up every required tail in the previous
list. The test substitutions check the determinant expansion separately.
The proof of spanning uses the coefficient matrices.

**Why does this work over the reals?** The same 38 pivot columns
work over the rationals. Their determinant is a unit modulo 101, so
solving with the same free coordinates gives rational coefficients
that reduce to those used here. In degree nine the columns consisting
of all products of a minor and a monomial of degree four span modulo
101. Some full-size determinant of that coefficient matrix survives
reduction. The columns therefore span over the rationals and the
reals. In particular every $x_i^9$ belongs to the ideal. All the minors
can vanish only at $x=0$. Checking points of a finite field alone
would not justify this conclusion.

The modular products use binary64 dot products of integer residues
between 0 and 100. Each sum is bounded by its length times $100^2$,
checked below $2^{31}$ before casting to signed integers. The small
elimination panels use signed 32-bit integers with at most 24 summands.
The expansion of a minor adds at most 13 reduced entries before
reducing again. No tolerance is used for a rank decision.

## The same test at wider launches

At each wider launch, withhold the last 13 readings from the square
system. Keep **all** initial rows when forming the remaining derivative
equations. Only after solving for the kernel, project each candidate
to six rows (the centre and the first five sums) and eleven columns
(those same entries and the first five left entries). Projection cannot
increase rank. Run the same quintic test in the 13 free coordinates
of the full kernel. If every degree-nine monomial vanishes, every free
coordinate is zero, even though only a subtable entered the minor test.

## What can remain hidden one reading short?

For widths one to three take the last column of the rational inverse
of $H$. This kills all but the final reading. For width four use the
[29-reading box](nine_rows.md). At widths five through eight the script
[empty_centre.py](empty_centre.py) constructs boxes as follows.

Set $N=8m-3$, $r=m-3$. Reduce the first $N$ rows over the rationals.
Choose a basis $K_0,\ldots,K_n$ of the kernel, where
$n+1=(m+1)(3m+2)/2-N$. Pivot the basis itself until every entry has
absolute value at most one. Each pivot on an entry larger than one
in magnitude increases the absolute determinant of the selected
coordinate square of the original basis by that factor. There are
only finitely many squares. The script checks the kernel equations
directly.

Fix one coefficient to one and look for $r$ independent left null
vectors with an identity block in chosen positions. Permute those
positions to the front in both rows and columns. Solve
$$
  G=K_0+\sum_{i=1}^n x_i K_i,\qquad Y=[I_r\mid y],\qquad YG=0 .
$$
The $r$ rows of $y$ have four entries each. Drop the strict lower
triangle of the first $r$ columns of $YG$. Indeed, once the remaining
columns vanish, those first $r$ columns equal $Y G_{\rm front} Y^\mathsf{T}$,
which is symmetric. This leaves
$r(2m+1)-r(r-1)/2=n+4r$ equations $F(z)$ for as many variables
$z=(x,y)$. At width five this gives 21 equations, with two left null
vectors and 13 free coefficients.

[Starting guesses](launch_seeds.json) came from numerical searches.
For example one can vary the kernel coefficients, take the left
singular vectors corresponding to the smallest $r$ singular values,
and apply Newton steps in coordinates adapted to these vectors.
The script refines each guess and checks a box about its final centre
$z_0$ without relying on convergence of the search.

**An actual root.** Let $J=F'(z_0)$. Take an approximate inverse $R$
with rational entries and write $a=\|R\|_\infty$ for the maximum
absolute row sum. The script rounds $J$ to a grid of mesh $10^{-60}$
and computes the defect of the rounded matrix by integer products.
Adding $(n+4r)a\,10^{-60}$ gives an upper bound $e$ on $\|I-RJ\|_\infty$.
On the closed box of radius $\rho=10^{-25}$ in the maximum norm,
each component of the quadratic remainder contains at most $4n$
products of displacements with coefficients of magnitude at most one.
For $B=4na$ the checks are
$$
  a\|F(z_0)\|_\infty+e\rho+B\rho^2<\rho,\qquad e+2B\rho<1 .
$$
Thus $z\mapsto z-RF(z)$ maps the box into itself and is a contraction.
Since $e<1$, $R$ is invertible, so the fixed point is a root.

**Two actual launches.** The $r$ independent null vectors limit the
whole rank to four. Throughout the box the error in an entry of $G$
is at most $n\rho$. With $M$ a bound on entry size, the error in a
determinant of order $k$ is at most $k!\,k\,n\rho M^{k-1}$ by changing
one factor at a time. The original centre entry stays away from zero.
On the remaining four indices of the symmetric block all four leading
determinants stay nonzero. Their signs, preceded by a plus sign,
change twice. The four pivots therefore have two signs of each kind.

At the smaller widths the exact leading determinants give at most two
pivots of each sign and full rank of the front block. In every case
the symmetric block can be written $U^\mathsf{T}U-V^\mathsf{T}V$ with
two rows in $U$ and two in $V$, padding by zeros if necessary.
The front block already has the rank of the rectangular table, so all
other columns lie in its range. Write them as
$U^\mathsf{T}P-V^\mathsf{T}Q$. The two lists $(U,P)$ and $(V,Q)$
now give the required difference of launch tables. Apply §1.19.21
to put their centres at one and zero. This last step is why the test
of the original centre entry matters.

## The first difference after agreement

Let $h$ be the next derivative row after $H_N$. Evaluating $h$ on a
rounded table can hide the difference by cancellation. Instead compute
the rational numbers $a_i=hK_i$ before using the box. With $x_i$ the
coefficients at its centre, the next difference before normalizing is
in the interval with midpoint and radius
$$
      a_0+\sum_{i=1}^n x_i a_i,\qquad
      \rho\sum_{i=1}^n |a_i|.
$$
The script checks that this interval excludes zero. Normalizing divides
the difference by the original $G_{00}$, whose sign has also been
certified. At width five the two boxes give opposite signs for the
quotient. At widths six through eight the supplied pairs separate
on readings 46, 54 and 62 respectively. For those widths we still have
to exclude other pairs agreeing that far.

There is a second reason to use the boxes. At each root the derivative
of $F$ is invertible by the same contraction bound. Consider any
first-order change of the table and its null vectors preserving all
$N+1$ readings and the null equations, keeping the identity block in
$Y$ fixed. The table change belongs to $\ker H_N$. Subtract a multiple
of $G$ to set its $K_0$ coefficient to zero. This leaves the linearized
null equations intact since $YG=0$. Now invertibility forces the
adjusted change and the variation in $Y$ to vanish. But $hG\ne0$,
so the multiple subtracted was zero as well. The next reading therefore
detects the remaining scale at these particular solutions. This still
leaves open the behavior at other tables.
