# One row in four

Can one occurrence be replaced by another when we differentiate?
An agreement at one date may last only until the next derivative.
Using a single coefficient twice in the equations gives a different
kind of agreement. Its derivative too must serve both occurrences.

Here is a hand calculation on the unforced shear of
[§1.22](../paper/A-PULSO.md#122-what-does-a-difference-need-from-the-agreement).
The positions of the shared rows matter, even at the same density.
So does the distinction between a fresh start and a point reached
after an interval of unforced motion.

## Two cancellations

Use $a_j=i^j\widehat V(K,j,0)$ on one full vertical line
of $u=2d\cos y\,e_x+V(x,y)e_z$, with $K\ne0$, $d\ne0$.
As in [One more diagonal](one-more-diagonal.md#keep-the-whole-line),
$$
 a'_j=-q_j a_j+D(a_{j-1}-a_{j+1}),\qquad
 q_j=K^2+j^2,\quad D=Kd,\quad D'=-D.                         \tag{1}
$$
In this note we compare the coefficients themselves, including
phase. Equation (1) also holds for the difference between two
solutions with the same shear. It suffices to compare with zero.

For a first example take $K=1$ with real rotated entries and
$a_{-j}=(-1)^j a_j$. At one date let the first eight entries be

| $j$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| $a_j$ | $A$ | 0 | $A$ | $z$ | $A$ | 0 | $A$ | 0 |

Take $A\ne0$. Both $a'_1$ and $a'_5$ vanish. The differences
$a_0-a_2$ and $a_4-a_6$ have derivatives $4A+dz$ and $20A+dz$.
Thus
$$
 a_1''=4dA+d^2 z,\qquad a_5''=20dA+d^2 z .
$$
Either second derivative can be made zero. The value at row 3
must serve both. Their difference is $16dA$ in the order $5,1$.
Since $a'_0=-A$ at this point, along the motion
$$
                 \frac{a_5-a_1}{(a_0-A)^2}\longrightarrow\frac{8d}{A}.
$$
[§1.22.6](../paper/A-PULSO.md#1226-can-the-agreement-occur-inside-the-motion)
realizes these finite prescriptions even at an interior date for
a suitable nonzero shear. The motion continues in every case.

## Two sets of rows

For the rest take arbitrary complex entries on the line, with
the spatial regularity of the paper. Define
$$
 S_b=\{n\in\mathbb Z:|n|=4j+b,\ j\ge0\},\qquad b=1,3 .
$$
Ask for $a_n,a'_n,a''_n,a'''_n$ to vanish at the same date for
every $n$ in the selected set.

* On $S_1$ this forces the entire line to vanish. Three derivatives
  are necessary in general at launch. We give a bound below.
* On $S_3$ there are nonzero smooth unforced launches satisfying
  all four conditions. But if the line has **any positive interval
  of unforced past** under (1), it must vanish.

These results use infinitely many specified rows and a finite
number of derivatives on each. They do not provide a finite test
for global existence.

## Where the same entry occurs

First work on the positive side with $n=n_j=4j+b$, $j\ge0$.
Suppose $a_n=a'_n=a''_n=0$. The first derivative gives
$a_{n-1}=a_{n+1}=A_j$. Put
$$
 T_j=D a_{n+2},\qquad W_j=a'''_n/D .
$$
Then $D a_{n-2}=T_{j-1}$. The row used on the right of one
cancellation is the row used on the left of the next. At the
first row use $T_{-1}=D a_{b-2}$ and $A_{-1}=a_{b-3}$.

From the second and third derivatives we get
$$
 \begin{aligned}
 T_{j-1}+T_j&=-4n A_j,\\
 W_j&=16n A_j+6n(T_{j-1}-T_j)+D^2(A_{j-1}-A_{j+1}).
 \end{aligned}                                                \tag{2}
$$
Indeed the difference of the neighboring rates is
$4n A_j+T_{j-1}+T_j$, which must vanish. Their common rate is
$$
 B=-(q_n+1)A_j+(T_{j-1}-T_j)/2 .
$$
Take their second derivatives from (1). Since $a_n$ and its
first two derivatives vanish, $W_j=a''_{n-1}-a''_{n+1}$, giving
$$
 W_j=4nB-(q_n+5)(T_{j-1}+T_j)+4n(T_{j-1}-T_j)
                      +D^2(A_{j-1}-A_{j+1}).
$$
Substitute for $B$ and the sum of the two $T$'s. In particular,
the constant $K^2$ in the decay rates cancels out of (2).

To handle the negative side apply the same calculation to
$\widetilde a_n=(-1)^n a_{-n}$, which satisfies (1) with the same $D$.

## Start at one

For $S_1$, the opposite row $-1$ supplies $T_{-1}=0$ and
$a_{-2}=a_0$, so $A_{-1}=A_0$. Take the real product of
the second equation of (2) with $A_j$. In the middle term the
first equation gives
$$
 6n\Re\big(\overline{A_j}(T_{j-1}-T_j)\big)
                 =\tfrac32(|T_j|^2-|T_{j-1}|^2).
$$
The last term cancels in neighboring pairs except at the ends.
Thus
$$
 \begin{aligned}
 \Re\sum_{j=0}^N\overline{A_j}W_j
 &=16\sum_{j=0}^N n_j|A_j|^2+\tfrac32|T_N|^2\\
 &\quad+D^2\big(|A_0|^2-\Re(\overline{A_N}A_{N+1})\big).
 \end{aligned}                                                \tag{3}
$$
If $W=0$, decay makes every $A_j$ zero on passing to the limit.
The first equation of (2), starting from $T_{-1}=0$, makes every
$T_j$ zero. Reflection finishes the line.

Without the third derivatives take any nonzero finitely supported
list $T_j$ on $j\ge0$. Set the selected rows to zero, use
$T_{-1}=0$ and set $A_j=-(T_{j-1}+T_j)/(4n_j)$. Fill the
other half by $a_{-n}=(-1)^n a_n$ and supply the opposite
longitudinal line by reality. These polynomial data have all the
specified zeros through the second derivative by (1) and (2).

There is also a limit on how sparse any such prescription can be.
For a finite integer interval $I$ allow the starting line to vary
freely on $I$ and set it to zero elsewhere. Derivatives through
order three use at most three steps to either side. For a set $S$
to determine every such line we need
$$
 4\,\#\{n\in S:\operatorname{dist}(n,I)\le3\}\ \ge\ \#I .
$$
Otherwise there are fewer linear equations than unknowns. This
proves the density bound of one quarter, attained by $S_1$.

### A bound when the third derivatives differ

Still assume agreement through the second derivative on $S_1$.
On the positive side write $E=\sum|A_j|^2$, $U=\sum |T_j|^2$.
By (3) and Cauchy–Schwarz, $16\sqrt E\le\|W\|_2$.
Repeat (3) after multiplying each summand by $n_j$. Since
$n_{j+1}-n_j=4$, this gives
$$
 \Re\sum n_j\overline{A_j}W_j
 =16\sum n_j^2|A_j|^2-6U+
 D^2\left(|A_0|^2+4\Re\sum\overline{A_j}A_{j+1}\right).
$$
All sums here start at $j=0$. Spatial $H^3$ suffices for the
boundary terms to vanish and for $W$ to be square summable by (2).
The first sum on the right, including its factor 16, is at most
$4U$ by (2). The parenthesis is at most $4E$. Hence
$$
 2U\le4D^2E+\tfrac12\sqrt U\|W\|_2
      \le4D^2E+U+\|W\|_2^2/16 .
$$
The squared norm on nonnegative rows is $2E+U/D^2$. Adding
the reflected estimate counts row zero twice, so
$$
 \sum_{n\in\mathbb Z}|a_n|^2
 \le\left(\frac3{128}+\frac1{16D^2}\right)
                 \sum_{n\in S_1}|a_n'''/D|^2 .                \tag{4}
$$
This bound is conditional on the lower three equalities. The
division by $D$ matters. At zero shear unselected rows evolve
independently of the selected ones.

## Move two places

For $S_3$ the left end of the positive calculation now consists
of $A_{-1}=a_0$, $T_{-1}=D a_1$ and $A_0=a_2$. The opposite
selected row $-3$ fixes none of these. Work with real entries and
supply the other half by $a_{-n}=(-1)^n a_n$.

Set $W_j=0$ for every $j$. Starting from the three entries,
(2) successively determines $T_j$ and $A_{j+1}$. For each $N$
choose a unit starting triple for which
$$
                       T_N=A_{N+1}=0 .
$$
Two homogeneous linear conditions on three real numbers allow
this. We need a limit of these triples whose **whole line** can
be used as smooth data.

For an integer $p\ge0$ put $\delta_p(n)=(n+4)^p-n^p$.
Multiplying (2) by $n^p A_j$ as in (3) gives, with all sums from
$j=0$ to $N$ and $n=n_j$ in each summand,
$$
 \begin{aligned}
 \tfrac32\sum\delta_p(n)T_j^2
 &=16\sum n^{p+1} A_j^2-\tfrac32\,3^p T_{-1}^2\\
 &\quad+D^2\left(3^p A_{-1}A_0+\sum\delta_p(n) A_j A_{j+1}\right).
 \end{aligned}                                                \tag{5}
$$
At $p=0$ this bounds $\sum n A_j^2$ independently of $N$.
At $p=1$ the left side is $6\sum T_j^2$. The first term on
the right is $\sum(T_{j-1}+T_j)^2\le 4\sum T_j^2+2T_{-1}^2$.
The last term is bounded by the preceding estimate. Thus
$\sum T_j^2$ is bounded too.

For $p\ge2$ the left side is at least $6p\sum n^{p-1}T_j^2$.
The first term on the right is
$\sum n^{p-1}(T_{j-1}+T_j)^2$. Shifting the index after bounding
the square by twice the sum of squares gives an upper bound
$$
 C_p+\sum(4n^{p-1}+C_p n^{p-2})T_j^2 .
$$
The cross term in (5) is bounded in absolute value by
$C_p\sum n^{p-1}A_j^2$ before multiplication by $D^2$.
By the first equation of (2) this uses only already bounded
weights of $T$. Induction now bounds every power, uniformly
in $N$ at fixed $D$.

Take a convergent subsequence of unit triples. Each fixed entry
converges by the recurrence, and each finite sum inherits the
bounds just proved. The limiting line decays faster than every
power and is nonzero since the starting triple still has norm one.
Fill the selected rows with zeros. The equations that led to (2)
give all three derivative zeros there. These are smooth spatial
data with a global unforced future.

## Could the same agreement have a past?

Let the conditions on $S_3$ hold at the end of an unforced
interval of length $\tau>0$. Work on the positive half without
assuming real entries or reflection symmetry. At the end, reverse
(2) with $W_j=0$ to find
$$
 \begin{aligned}
 T_{j-1}&=-T_j-4n A_j,\\
 A_{j-1}&=A_{j+1}
       +\big(12n T_j+(24n^2-16n)A_j\big)/D^2 .
 \end{aligned}
$$
Thus for $v_j=(A_{j-1},T_{j-1},A_j)$ and $J\ge1$,
$$
             \|v_0\|_\infty\le (C J^2)^J\|v_J\|_\infty          \tag{6}
$$
for a fixed $C$ depending on $|D|$ at that date.

On the interval let $M$ bound the magnitudes of all rows and
$B$ bound $|D|$. The three entries of $v_J$ use rows
$4J-2,4J+1,4J+2$. Integrate (1) with the diagonal decay factor,
then repeat on each neighboring term, stopping after $2J$ steps.
For $J\ge2$ every row visited has index at least $J$.

* Terms reaching the starting date after $i<2J$ neighbor steps
  acquire at most $e^{-J^2\tau}$ from the decay factors, since
  the durations add to $\tau$. There are at most $2^i$ choices
  and the ordered integration region has volume $\tau^i/i!$.
* The remaining terms have taken $2J$ steps. For each step the
  decay factor integrates to at most $1/J^2$, uniformly in the
  upper integration limit.

Including the factor of $D$ in $T_{J-1}$ gives
$$
 \|v_J\|_\infty\le \max(1,B)M
 \left(e^{-J^2\tau+2B\tau}+(2B/J^2)^{2J}\right).
$$
Multiplying by $(C J^2)^J$ still gives a quantity tending to
zero. Thus $v_0=0$. Compute forward by (2) and reflect to obtain
zero on the whole line.

The smooth nonzero examples above are therefore impossible at
an interior date of (1), however short the required past.
[What the high rows determine](positive-past.md) shows why
even agreement on one sufficiently remote half of the selected
rows suffices in the presence of such a past. The conclusion
compares states of this shear with a specified equation. It says
nothing about whether a general forced run attains its requested
horizon.
