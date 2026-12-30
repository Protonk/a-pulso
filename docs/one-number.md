# Which number can the row supply?

In [Which Number Should Dido Send?](https://github.com/Protonk/landfall/blob/0ae637a90ae33828bc557e74b4085e2343cd1427/papers/optimal-recovery/WHICH-NUMBER-SHOULD-DIDO-SEND.md#someone-who-must-keep-listening)
the same fraction can arrive at two different ticks. One more
zero can leave both ticks possible and leave every rate possible
while excluding a particular rate at a particular tick.
For instance, after that zero $71/120$ can still be the
*message* at tick 16. It can no longer be the *rate* there,
since $17\cdot71/120>10$ and the new count is nine.

Try this on Eve's own walk. Keep the original midpoint $71/120$,
the current tick and just the latest total count. The midpoint
recovers the original rate interval $[7/12,3/5)$. For multiplier
$3/2$ the count at tick $n$ is the largest $k$ with
$2^{n+k}\le 3^n$. It is 31 at **both** ticks 53 and 54.
Intersect the original interval with $[31/n,32/n)$ each time.

| Tick | Count | Rates still possible |
| ---: | ---: | --- |
| 53 | 31 | $[31/53,3/5)$ |
| 54 | 31 | $[7/12,16/27)$ |

At tick 54 we can no longer exclude $7/12$. We can now exclude
every past that had made sixteen halvings by tick 27. The tick
advanced and the previous count was overwritten. Keeping both
counts would give $[31/53,16/27)$.

Here we ask how much of a row's address we can discard in
comparing two unforced motions. The date stays fixed. What
varies is the positive integer row index.

## One number at a time

Use [the shear with a positive past](positive-past.md). In each
motion, on one longitudinal line $K\ne0$, the rotated entries
$a_n=i^n\widehat V(K,n,0)$ solve
$$
 a'_n=-(K^2+n^2)a_n+D(t)(a_{n-1}-a_{n+1}),\qquad
 D(t)=D(0)e^{-t},\qquad E=|D(0)|>0.                       \tag{1}
$$
Each line has bounded entries on some $[-\delta,0]$ of positive
length. The lengths of the intervals may differ. At zero put
$M_n=|a_n|^2$ and use the following real number, in fixed units,
$$
              Y_n=M_n\log(1+1/M_n)+M'_n.                    \tag{2}
$$
Use the natural logarithm and set $Y_n=0$ when $M_n=0$.
The first term extends continuously by zero and $M'_n$ is then
zero. This is a choice of what to keep. Computing it requires
both the power and its actual rate at the same row. The formula
uses neither the address $n$ nor the shear magnitude $E$.

**With the addresses.** Two lines either agree in the sense
below or their lists of $Y_n$ are in one strict order for all
sufficiently large positive $n$. Thus exact agreement on *any*
unbounded set of common indices suffices. Even equal sums over
arbitrarily remote finite blocks suffice, with the same nonnegative
weights on both sides and at least one positive weight per block.

Alternatively, equality of $M$ on one unbounded set of common
indices and equality of $M'$ on another suffice. These sets
may be disjoint.

**Without the addresses.** Suppose $Y_n=\widetilde Y_j$ for
pairs with both indices tending to infinity.

* If the two magnitudes $E$ are known to be the same, the
  matching indices are eventually equal on nonzero lines.
  The lines agree.
* If the magnitudes are free, matching arbitrarily remote
  **pairs of neighbors** suffices. Each match now compares
  $(Y_n,Y_{n+1})$ to $(\widetilde Y_j,\widetilde Y_{j+1})$.
* With free magnitudes, isolated matches can fail. Two fixed
  nonzero lines with different magnitudes can have infinitely
  many common values. We give a construction and a bound on
  how often it can succeed.

Agreement means either two zero lines, or equality of $E$ and
$K^2$ and the same entire rotated line on the common interval
up to two symmetries. First use $a_n\mapsto(-1)^n a_n$ if
necessary to align the signs of $D$. Then allow one orthogonal
map of the plane, common to all rows and dates. These are the
symmetries of the comparison on *one* longitudinal line.
A zero line gives no information about the parameters.

## How the logarithm separates two terms

Make $D(0)$ positive by the sign choice above. Write
$$
 s_n=\frac{E^n}{n!(n-1)!},\qquad
 b_n(t)=e^{K^2t}\frac{n!(n-1)!}{D(t)^n}a_n(t).
$$
For a nonzero line, (5) of [the earlier calculation](positive-past.md#the-first-nonzero-taylor-coefficient-of-the-limit)
gives a nonnegative integer $m$ and a vector $v\ne0$ with
$$
 b_n(0)=n^{-m}(v+O(1/n)),\qquad
 b'_n(0)=n^{-m}(mnv+O(1)).
$$
Put $c=|v|$. Then $M_n=s_n^2 n^{-2m}(c^2+O(1/n))$ and
$M'_n/M_n=2(m-1)n+O(1)$. Since
$\log(n!(n-1)!)=2n\log n-2n+O(1)$, we get
$$
 Y_n=4c^2s_n^2 n^{1-2m}\log n
 \left(1+\frac{m-3-\log E}{2\log n}+O(1/n)\right).           \tag{3}
$$
In particular $Y_n$ is eventually positive,
$\log Y_n\sim-4n\log n$, and
$$
                       n^4Y_{n+1}/Y_n\longrightarrow E^2.    \tag{4}
$$
Thus $Y_n$ eventually decreases strictly. Different $E$ give
strict eventual order on common indices for both $M$ and $Y$
by the exponential factor. We can now take $E$ common and both
lines nonzero.

We need expansions to every fixed order. Write $x=1/n$ and
$x_\pm=x/(1\pm x)$. The normalized equation is
$$
 b_{n-1}-b_n=\frac{x^2}{1-x} b'_n
                 +\frac{D(t)^2 x^4}{1-x^2}b_{n+1}.          \tag{5}
$$
Work on a small complex time disk, continuing each real
coordinate separately. The earlier calculation gives an
analytic limit $F$ with $b_n=F+O(x)$. The error in (5) on
substituting $F$ is $O(x^2)$.

Suppose a polynomial through degree $k$ in $x$ approximates
$b_n$ to $O(x^{k+1})$ and leaves error $O(x^{k+2})$ in (5).
Use $x_-$ and $x_+$ in place of $x$ at the two neighbors.
Adding $f(t)x^{k+1}$ changes the coefficient at $x^{k+2}$
in the left side minus the right side by $(k+1)f$. Choose
$f$ to cancel it. The new remainder $r_n$ and its time
derivative are $O(x^{k+1})$ on a smaller disk by Cauchy's
estimate. Now (5) gives $r_{n-1}-r_n=O(x^{k+3})$. Summing
from infinity improves $r_n$ to $O(x^{k+2})$. This proves
the expansion and permits time differentiation to any fixed
order. We never need convergence in $x$.

Let $B$ be the resulting formal series at zero and $\dot B$
that of the time derivative. In complex coordinates, with bars
conjugating coefficients, the expansions of $M_n/s_n^2$ and
$M'_n/s_n^2$ are respectively
$$
 Q=B\bar B,\qquad
 R=2\Re(\bar B\dot B)-2(K^2+x^{-1})Q .
$$
A first unequal coefficient in either series gives that
comparison a strict eventual sign. For the single comparison
in (2) use the mean value theorem. At every intermediate power
$u$ between the two powers at row $n$,
$$
 \frac{d}{du}\big(u\log(1+1/u)\big)
       =\log(1+1/u)-\frac{1}{1+u}\sim4n\log n.
$$
Thus after division by $s_n^2$ the first discrepancy in $Q$
is multiplied by a factor asymptotic to $4n\log n$. The first
discrepancy in $R$ has a pure integer power of $n$. Even if
the powers tie, the logarithm gives a strict eventual order.
A difference zero to every order stays so after multiplication
by this factor. Consequently either kind of agreement on
unbounded sets forces **both** formal series to agree.

## Where the two comparisons meet

What entitles us to put the two series together even if no
row furnished both tests? The two lines are fixed. In each,
one neighbor product enters the equations at both its ends.

Form the series
$$
 W=\frac{B(x_+)}{B(x)}=1-mx+O(x^2),\qquad P=Q\Re W.
$$
The division is valid since $B$ has finite order $m$.
The squared modulus of $W$ is $Q(x_+)/Q(x)$, the same for
both lines. Since $\Im W=O(x^2)$ and the real part starts
at one, the two real parts differ by $O(x^4)$. In particular
$\Delta P=O(x^4 Q)$, writing $\Delta$ for the difference
between lines.

The squared-length equation from (1), divided by $2s_n^2$,
gives the Laurent series identity
$$
 \frac R2+(K^2+x^{-2})Q
    =(1-x)x^{-2}P(x_-)-\frac{E^2x^2}{1+x}P(x).              \tag{6}
$$
The difference between the right sides is $O(x^2 Q)$, so
$K^2$ agrees.
If $\Delta P$ had a first nonzero term of degree $k$, its
predecessor in (6) would contribute at degree $k-2$ and its
successor at $k+2$. Hence $P$ agrees.

We now have equal real parts of $W$ and equal squares of the
imaginary parts. There are no zero divisors in real formal
series. One choice of conjugation therefore aligns $W$ to
**all** orders. The ratio $U$ of the two aligned series $B$
is a unit satisfying $U(x_+)=U(x)$. A first nonconstant term
$u_kx^k$ would give $-ku_kx^{k+1}$ as the leading term of
the difference. So $U$ is constant, of modulus one.

After this rotation the normalized difference is smaller
than every power of $1/n$. It solves the same linear equation.
By (5) of [the earlier calculation](positive-past.md#the-first-nonzero-taylor-coefficient-of-the-limit)
a nonzero such difference with a positive past would have a
first nonzero power. This last step turns agreement of series
into agreement of actual histories.

## Withhold the indices

First let $E$ agree. By eventual monotonicity and (3) the
difference $j-n$ at a match is bounded. Indeed, at a fixed
integer shift $h$,
$$
 \frac{s_{n+h}^2}{s_n^2}=E^{2h}n^{-4h}(1+O(1/n)).
$$
Shifts of both signs larger in absolute value than
$|m-\widetilde m|/2$ bracket the match. For any shift occurring
infinitely often, (3) requires first $m=\widetilde m+2h$,
then $c^2=\widetilde c^2 E^{2h}$. Comparing the coefficients
of $1/\log n$ now gives $m=\widetilde m$, hence $h=0$.
This brings us back to common indices.

If $E$ is free, (3) still forces $j/n\to1$ at any unbounded
sequence of matches. If the next values match as well, (4)
then gives $E=\widetilde E$. This proves the assertion about
neighbors.

## Two different magnitudes with infinitely many matches

Fix $K=1$ and a duration $\tau>0$. Use two disjoint closed
intervals of positive magnitudes with nonempty interiors and
$E e^\tau<1/4$. Take nonzero polynomial launches real in the
rotated coordinates and even in $y$ before rotation, one at
an interior magnitude in each interval. Keep the first line
fixed. Vary the second launch and magnitude in summably small
steps, small enough in total to keep the launch nonzero in
$H^3$ and the magnitude inside its interval.

Suppose we have already matched finitely many reports on
the second line at indices $j\ge2$ separated by more than two.
Use stars for its present values. Take a finite head of rows
$0,\ldots,J$ containing the launch support on that side and
all the triples $j-1,j,j+1$. For a nearby magnitude $E$
keep the entire terminal head fixed except for
$$
 a_{j-1}(E)=a^*_{j+1}+\frac{E_*}{E}(a^*_{j-1}-a^*_{j+1})
$$
at each protected index. This keeps $a_j$ and $a'_j$ fixed by
(1). By [§1.22.6](../paper/A-PULSO.md#1226-can-the-agreement-occur-inside-the-motion)
the finite map from launches supported on this head and their
reflections to the terminal head is invertible. It depends
continuously on $E$ by the integral iteration for (1), so its
inverse does too. We can realize the whole change inside any
prescribed positive step allowance.

Choose two different magnitudes $E_-<E_+$ within this small
neighborhood. For a new large index $j$ the logarithms of
the reports at the two endpoints differ by
$$
                     2j\log(E_+/E_-)+O(\log j)
$$
by (3). At that height the reference list has indices $n\sim j$
and successive logarithms spaced by $4\log n+O(1)$ by (4).
Some reference value therefore lies strictly between the two
endpoint values. Apply the intermediate value theorem to
$Y_j$ itself, which stays continuous even at zero. This adds
one exact match, as far out as desired. Only the two fixed
endpoints needed asymptotics at this step.

Repeat. The launches converge in $H^3$, the magnitudes
converge and stay separated from the reference magnitude.
Each fixed terminal entry and its rate are continuous in
these data by the same integral iteration and (1). Thus
**every** match survives on the limiting line.

## Three matches and the same middle one

There is a limit on how often this can work. For two fixed
nonzero lines with $E\ne\widetilde E$ the number of indices
in $[N,2N]$ matching *any* positive index on the other line is
$$
                      O\big((N/\log N)^{2/3}\big).           \tag{7}
$$
The constant may depend on the two lines.

Write $Z_n=-\log Y_n$ on the eventual positive tail. With
$\nabla Z_n=Z_{n+1}-Z_n$ we have
$$
 \begin{aligned}
 Z_n&=4n\log n-(4+2\log E)n+O(\log n),\\
 \nabla Z_n&=4\log n-2\log E+O(1/n),\\
 \nabla^2 Z_n&=4/n+O(1/n^2).
 \end{aligned}                                                \tag{8}
$$
For the differences, separate $-2\log s_n$, whose first
difference is exactly $2\log(n(n+1)/E)$. The remaining
term is $-\log(Y_n/s_n^2)$. To justify differencing it, write
$$
 Y_n/s_n^2=(M_n/s_n^2)
     \big(-2\log s_n-\log(M_n/s_n^2)+\log(1+M_n)+M'_n/M_n\big).
$$
Expand the factors using (5) and Stirling's expansion through
relative error $O(n^{-3})$ in the product. The first factor
starts at $c^2n^{-2m}$, the bracket at $4n\log n$, and
$\log(1+M_n)$ is smaller than every inverse power. The resulting
smooth approximants are finite sums of powers of $n$ times
constants or $\log n$. Their logarithms have first and second
derivatives $O(1/n)$ and $O(1/n^2)$ respectively. The remaining
absolute error in the logarithm is $O(n^{-3})$ even before
taking differences. This gives (8).

Take three matches in increasing index order,
$$
 \begin{array}{ccccc}
 n & & n+h & & n+h+k \\
 j & & j+\tilde h & & j+\tilde h+\tilde k .
 \end{array}
$$
Both lists increase in this order for $Z$ sufficiently large.
Finitely many early entries can be discarded since $Y_n\to0$
through positive values. Put
$$
 H=h+k,\quad \widetilde H=\tilde h+\tilde k,\quad
 a=\tilde h/h,\quad b=\tilde k/k,\quad d=\tfrac12\log(\widetilde E/E).
$$
Suppose along a sequence of triples that
$H=o((n\log^2 n)^{1/3})$. The first line of (8) at the first
match gives $j/n\to1$ and then, by subtraction,
$$
                      j/n=1+d/\log n+o(1/\log n).
$$
The same leading equivalence holds at the other two matches.
The first differences in (8) throughout the two short ranges
are therefore $4\log n-2\log E+o(1)$ and
$4\log n-2\log\widetilde E+o(1)$. Taking ratios of their
averages gives the same expansion $1+d/\log n+o(1/\log n)$
for each of $a,b,\widetilde H/H$.

Let $A,B$ be the slopes of $Z$ on the two successive gaps
and use tildes on the second line. The matches give
$A=a\widetilde A$ and $B=b\widetilde B$. Because the two
gaps use the very same middle index, the average separation
of first-difference indices across the two gaps is $H/2$.
Averaging the last estimate of (8) therefore gives
$$
 B-A=\frac{2H}{n}\left(1+O((H+1)/n)\right)
$$
and likewise on the other line. Subtract the two calculations,
$$
 \begin{aligned}
 (b-a)\widetilde B
    &=(B-A)-a(\widetilde B-\widetilde A)\\
    &=\frac{2H}{n}
      \left(1-a\frac{\widetilde H}{H}\frac{n}{j}
                                      +o(1/\log n)\right),\\
 b-a&=\left(-\frac d2+o(1)\right)\frac{H}{n\log^2 n}.
 \end{aligned}
$$
This is nonzero since $d\ne0$. Yet two distinct ratios of
integer gaps have $|b-a|\ge1/(hk)\ge4/H^2$, a contradiction.

Thus every sufficiently remote triple spans at least a fixed
positive multiple of $(n\log^2 n)^{1/3}$. Grouping matches
in $[N,2N]$ by threes proves (7). In particular, close triples
can replace the promise of adjacency. Even the condition
$Z_{n+H}-Z_n=o(Z_n^{1/3}(\log Z_n)^{4/3})$ along such triples
can be checked from the values alone. By (8) it implies the
small span just ruled out for different magnitudes.

## What a finite list leaves free

Fix a nonzero line and a positive duration. Any finite list of
these row tests can be matched by a different line at the same
shear.
In fact, for any integer $L>m$ choose a nonzero perturbation
of the launch with these homogeneous linear conditions.

* Its terminal entries vanish at each tested row and its two
  neighbors.
* The first $L$ Taylor coefficients of its limit function $F$
  vanish at the terminal date.

Use more independent polynomial launches than real conditions.
The resulting difference has a nonzero terminal line by the
positive-past calculation. At a terminal row where this
difference is nonzero, choose its sign so that adding it
increases that row's squared length. This excludes a common
orthogonal map. The prescribed tests agree exactly. The
estimates preceding (3) give normalized
power and rate differences of orders $O(n^{-m-L})$ and
$O(n^{1-m-L})$, respectively. The relative error in $Y$ is
therefore $O(n^{m-L})$.

We can make the agreement this close for any chosen $L$,
changing the rival with $L$. The determination result uses
infinitely many exact comparisons with one fixed rival.
For a different question, what a fixed bound on earlier
launches can exclude with just three neighboring rows, see
[Two ways round the middle row](two-ways-round.md).
