# What does a positive past put in the high rows?

At a fresh launch the squared lengths on a whole shear line can
agree to arbitrarily many orders without deciding the relative
directions. [One more diagonal](one-more-diagonal.md) gives examples
with every neighbor transfer nonzero.

Now require **both** lines to have reached the date by unforced
motion, even for arbitrarily short positive intervals. On just the
high positive rows, the lengths and **one** derivative of their
squares suffice. Even the magnitude of the shear can be left
unspecified.

This hand calculation concerns the shear equation in
[§1.22](../paper/A-PULSO.md#122-what-does-a-difference-need-from-the-agreement).
It requires exact data at infinitely many frequencies. We give no
stability bound for the recovery from those data.

## What is determined

Write the comparison date as $0$. On a fixed line $K\ne0$ use
the rotated coefficients $a_n=i^n\widehat V(K,n,0)$, $n\in\mathbb Z$.
Put $D=Kd$ for the horizontal shear $2d\cos y\,e_x$. We have
$$
 a_n'=-(K^2+n^2)a_n+D(a_{n-1}-a_{n+1}),\qquad
 D(t)=D(0)e^{-t},\quad D(0)\in\mathbb R\setminus\{0\}.          \tag{1}
$$
Require (1) on some $[-\delta,0]$ with $\delta>0$ and the rows
uniformly bounded there. This holds on compact intervals of the
unforced shear. The two histories may be of different lengths.

**Claim.** Suppose two lines agree on
$$
                  |a_n|^2,\qquad (|a_n|^2)'
$$
at $0$ for all sufficiently large positive $n$. Either both lines
vanish or they have the same $|D(0)|$. In the latter case, if
necessary, change one line by $a_n\mapsto(-1)^n a_n$ to make
the signs of $D$ agree. This is translation by $\pi$ in $y$.
One common orthogonal map of the real plane of the rotated entries
then identifies the entire lines, including their common history.

The ambiguity is genuine. A common phase and a common conjugation
of the rotated entries commute with (1). Neither changes the given
numbers. The zero line alone supplies no information about $D$.
The orthogonal map is for this one line. Different longitudinal
frequencies can have different choices, subject to reality.

## Normalize the positive rows

For $n\ge1$ put
$$
 b_n(t)=e^{K^2t}\frac{n!(n-1)!}{D(t)^n}\,a_n(t),\qquad
 \lambda_n=n(n-1),\qquad \mu_n=n(n+1).
$$
Direct differentiation gives, for $n\ge2$,
$$
 b_n'=\lambda_n(b_{n-1}-b_n)-\frac{D^2}{\mu_n}b_{n+1}.        \tag{2}
$$
We first prove that the $b_n$ are uniformly bounded on a complex
disk about $0$. The factorials make this the step requiring a past.

Truncate (1) to $[-N,N]$ with zero exterior and start with the given
entries at $-\delta$. The original, unnormalized rows have a common
bound on compact subsets of $\Re z>-\delta$, independent of $N$.
Indeed, iterate the integral equation on the segment from $-\delta$
to $z$, as in [§1.19.2](../paper/A-PULSO.md#1192-continue-the-row-computation).
The diagonal factors have modulus at most one. If $M$ bounds the
initial entries and $B_0$ bounds $|D|$ on the segments, terms with
$r$ neighbor steps total at most
$$
                   M(2B_0|z+\delta|)^r/r! .
$$
For any fixed row and order the terms stabilize as $N$ increases.
The series thus converges to holomorphic rows, and iteration on
the real interval with the same factorial remainder identifies
them with the given motion.

Take a small closed disk about $0$ and $h>0$ so all segments
$[z-h,z]$ for $z$ in the disk lie in this half-plane. Work first
with the truncations. The unnormalized bound and the positive
lower bound on $|D|$ on this compact set allow us to dominate
$|b_n(z-h)|$ by
$$
                   w_n=C A^n n!(n-1)!,\qquad A\ge1 .
$$
Increase $C$ so that $w_1$ bounds the first normalized row
throughout every segment. Let $B$ bound $|D|^2$ there.

Along a horizontal segment, the absolute values in (2) are bounded
above by the solution with initial vector $w$ and constant real
matrix $L$ on $1,\ldots,N$ given by
$$
 (Lx)_1=0,\qquad
 (Lx)_n=\lambda_n(x_{n-1}-x_n)+B x_{n+1}/\mu_n,\qquad x_{N+1}=0 .
$$
Indeed the first row is bounded by construction. For the others,
integrate against the positive diagonal decay factor, take absolute
values and iterate the resulting inequalities.

Put $P=L-BI$. The matrix $e^{sP}$ has nonnegative entries and
row sums at most one for $s\ge0$. For instance use the limit of
$(I+sP/m)^m$ with $m$ sufficiently large for each finite matrix.
At $n\ge2$,
$$
 (Pw)_n\le (A^{-1}+AB-\lambda_n-B)w_n .
$$
Since $\log w_n=O(n\log n)$, there are $C_0,c>0$ independent of
the truncation such that
$$
 Pw\le C_0\mathbf1-c\Phi(w),\qquad
 \Phi(x)=x(\max\{\log x,0\})^{3/2},\quad \Phi(0)=0 .
$$
The function $\Phi$ is convex. Apply $e^{sP}$ and Jensen's
inequality, putting unused weight at zero. Every component
$Y=(e^{sP}w)_n$ satisfies
$$
                       Y'\le C_0-c\Phi(Y).
$$
Above a fixed threshold $Y>1$ this gives
$((\log Y)^{-1/2})'\ge c/4$. Thus at $s=h$ either $Y$ is below
the threshold or $Y\le\exp((4/(ch))^2)$. The derivative at the
threshold prevents an upward crossing. Restoring the factor
$e^{Bh}$ bounds $e^{hL}w$ uniformly. Pass to the limit at each
fixed row to obtain the promised uniform holomorphic bound on
the disk.

## The first nonzero Taylor coefficient of the limit

Use real scalar solutions first. In the complex case apply the
argument to real linear projections of the initial values, each
continued holomorphically by (1).

By (2) and Cauchy's estimate on a smaller disk,
$b_{n-1}-b_n=O(n^{-2})$ there. Let $F$ be the holomorphic limit.
Summing the differences gives
$$
 b=F+\Lambda b,\qquad
 (\Lambda u)_n=\sum_{i>n}\frac{1}{\lambda_i}
           \left(u_i'+\frac{D^2}{\mu_i}u_{i+1}\right),        \tag{3}
$$
where $F$ on the right denotes the constant sequence of functions.
For concentric disks of radii $r,r+R$ inside the bounded region,
write $\|u\|_{r+R}$ for the supremum over all entries on the larger
disk. Then for $k\ge1$
$$
 \|(\Lambda^k u)_n\|_r
 \le (k/R+B)^k\,\frac{n^{-k}}{k!}\,\|u\|_{r+R}.                \tag{4}
$$
Indeed divide the radius difference into $k$ equal steps. At
each one Cauchy's estimate costs at most $k/R$ for the derivative,
and the other term costs at most $B$. The summation indices
strictly increase even when we take the second term. The sum of
the products of $k$ weights $1/\lambda_i$ at increasing indices
is at most $1/k!$ times the $k$th power of
$\sum_{i>n}1/\lambda_i=1/n$.

If $F$ vanished identically, (3) would give $b=\Lambda^k b$
for all $k$. For sufficiently large fixed $n$ the right side of
(4) tends to zero as $k$ increases, by $k!\ge(k/e)^k$. Thus
every sufficiently high row would vanish on a disk. Two consecutive
identically zero rows in (1) force the next lower one to vanish.
Induction and analytic continuation then give zero everywhere.

Otherwise let $m$ be the order of vanishing of $F$ at $0$, allowing
$m=0$, and put $c_m=F^{(m)}(0)/m!$. We claim
$$
 \begin{aligned}
 b_n(0)&=c_m n^{-m}+O(n^{-m-1}),\\
 b_n(0)-b_{n+1}(0)&=m c_m n^{-m-1}+O(n^{-m-2}).
 \end{aligned}                                                \tag{5}
$$
Iterate (3) through $\Lambda^m F$. The remainder is
$O(n^{-m-1})$ on a disk by (4). At zero only the term using
$m$ derivatives on $F$ survives. Its factor is the sum of the
products of $m$ weights at increasing indices. This sum is
$n^{-m}/m!+O(n^{-m-1})$. Indeed the terms with a repeated
index in the unrestricted power are bounded for $m\ge2$ by
$\binom m2 n^{-(m-2)}\sum_{i>n}\lambda_i^{-2}=O(n^{-m-1})$.
For zero or one factor the formula is exact.

For $m\ge1$ stop one step earlier and differentiate the expansion.
Cauchy's estimate on a smaller disk controls the differentiated
remainder by $O(n^{-m})$. The same argument gives
$b_n'(0)=m c_m n^{1-m}+O(n^{-m})$. For $m=0$ the derivative
is bounded. Apply (2) at $n+1$ for the second line of (5).

## What the tail decides

A real projection of the rotated solution that is nonzero somewhere
on the interval has at most finitely many zeros on the positive
tail at the comparison date, by (5). In particular a solution
vanishing on that tail at **one date** is zero on its whole
interval. This applies to differences at a common $D$.

For a nonzero complex line the leading real component or components
in (5) give $|b_n(0)|\sim c n^{-m}$ with $c>0$. Thus
$$
              |D(0)|=\lim_{n\to\infty} n(n+1)
                        \frac{|a_{n+1}(0)|}{|a_n(0)|}.        \tag{6}
$$
All denominators are eventually nonzero. We may now make the
signs of $D$ agree as in the claim, and hence use the same $D(t)$.

There is one more consequence of (5). In dimension two choose
orthonormal coordinates so the first nonzero vector coefficient
of the limit function points along the first axis. If the other
projection vanishes identically, all consecutive signed areas
vanish. Otherwise the two projections have orders $m<l$. Write
$x_n,y_n$ for the two coordinates of $b_n(0)$. By using the
**differences** in (5) we obtain
$$
 \begin{aligned}
 x_n y_{n+1}-y_n x_{n+1}
 &= y_n(x_n-x_{n+1})-x_n(y_n-y_{n+1})\\
 &= (m-l)c_m c_l\,n^{-m-l-1}+O(n^{-m-l-2}).
 \end{aligned}
$$
The two leading coefficients are real and nonzero. Undoing the
normalization multiplies every neighboring area by a factor of
the same sign, that of $D(0)$. So the signed areas of consecutive
$a_n$ are either all zero or eventually of **one strict sign**.

Now let $M_n=|a_n|^2$ and $P_n=\Re(\overline{a_n}a_{n+1})$.
The equation
$$
 M'_n+2(K^2+n^2)M_n=2D(P_{n-1}-P_n)
$$
shows that the two lists of $P_n$ agree eventually. Their
difference is constant there and tends to zero by (5).
The absolute area of each pair is
$\sqrt{M_n M_{n+1}-P_n^2}$. Since each list has a single
eventual sign when these areas are nonzero, one common reflection
if necessary makes all the signed areas agree on a tail.

Rotate one nonzero entry far enough out into agreement. Each
subsequent entry is determined by its real product and signed
area with its predecessor. Equivalently we know both parts of
$\overline{a_n}a_{n+1}$ and can divide by $\overline{a_n}$.
One common orthogonal map therefore identifies the tails.
Apply the zero-tail conclusion to the difference of the aligned
solutions. This proves the claim.

Even if $K$ had been withheld, its square could be recovered
on a nonzero line. Put $r_n=\sqrt{M_n}$. By (5) the cosine
between neighboring normalized vectors approaches one. Its sine
is $O(n^{-2})$ by the area computation, since $l-m\ge1$ in the
two-dimensional case. Undoing the normalization gives
$P_{n-1}/(r_{n-1}r_n)=\operatorname{sign}(D)(1+O(n^{-4}))$.
By (6) the ratio $r_{n-1}/r_n$ is $O(n^2)$ and $r_{n+1}/r_n$
is $O(n^{-2})$. Hence the squared-length equation gives
$$
 K^2=\lim_{n\to\infty}
       \left(|D(0)|\frac{r_{n-1}}{r_n}-n^2-\frac{M'_n}{2M_n}\right).
$$

Reflection of the indices by $\widetilde a_n=(-1)^n a_{-n}$ gives
the same result from the negative tail. In particular, even if
competitors may be fresh launches, the least order in
[the intervening-span test](one-more-diagonal.md#when-have-we-finished)
is finite for each fixed line with a positive past. For a line
spanning the plane, remote neighboring pairs on both sides span
it, so a marked interval cannot be arbitrarily long. For a line
of real dimension one there are no remote gaps. When both
competitors have a past, the first derivative already suffices.

## Where the past entered

Suppose just the first line has a past and its rotated entries
span the plane. Take three consecutive entries far enough out
that both pairs have nonzero area. Reflect all entries after
the middle one across its real span. This is smooth launch data
with every length and every neighbor product unchanged. It
therefore preserves every first derivative of a squared length.
The product of the two outside entries changes. No common
orthogonal map can do this. By the result above this launch
cannot have a positive past under (1).

There is also a consequence for
[one row in four](one-row-in-four.md#could-the-same-agreement-have-a-past).
If the four equalities there hold only at sufficiently high
**positive** indices $4j+3$, the same reversed recurrence and
decay estimate, starting at a later $j$, force a zero positive
tail. That already determines the whole line at positive age.

The conclusion uses the unforced equation on the interval and is
specific to this shear. Also, (5) makes the lengths in (6) extremely
small. Compare a fixed nonzero line with zero at the same shear.
As the first retained index goes to infinity, the supremum over
the retained rows of both $M_n$ and $|M'_n|$ goes to zero by (1)
and (5). The difference of the whole lines stays fixed. There can
be no uniform recovery bound tending to zero with these absolute
errors independently of where the retained tail begins.
