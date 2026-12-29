# The weaver’s riddle

> My whole cloth is the infinite square grid, extending in all four directions. Each vertex bears a positive integer. Across any unit edge the two integers are different, with the larger strictly less than twice the smaller.
>
> In each unit square multiply the opposite corners. The two products must differ by exactly one. I embroider the diagonal with the larger product.
>
> Two of my cloths, laid one on top of the other, have different embroidery on a finite, nonempty set of squares. What is the smallest possible number of such squares? Does the answer change if only finitely many vertices have different integers?
>
> And can I weave a single cloth with this curious property? There is another legal filling of the grid differing from mine in finitely many places, but every different legal filling differs from mine on at least a million vertices.
>
> What is the arithmetic that holds my cloth together?

## The exchange

We put just this riddle to Opus 5.6 at high effort. We had tried
bringing two paths of fractions back together and asking what a
necklace of denominators remembers. The cloth let us ask about
overlapping calculations without naming a first move.

We agreed on **two squares**, then **four**. For the last question
our numbers climbed past half a million. Opus kept them all between
two and seven. When we checked its construction, we found it had
given us something stronger. There is **exactly one** other filling
at finite distance, and every one of its 1,000,001 differences
is compulsory.

We disagreed about one sentence in the answer. [The last comparison](#where-can-a-difference-end)
shows what changes when a column has no ends.

## Where the cloth came from

In [*What Must Be Put Right*](https://github.com/Protonk/landfall/blob/0ae637a90ae33828bc557e74b4085e2343cd1427/papers/what-must-be-put-right/WHAT-MUST-BE-PUT-RIGHT.md)
a row of squares has a divider in some of its gaps. The run lengths
are the digits of a continued fraction $[0;a_1,\ldots,a_m]$. The
last gap distinguishes the two histories of a stopped fraction.
For instance $(3)$ and $(2,1)$ give $1/3$. One more square gives
$1/4$ in the first case and $2/5$ in the second, however the new gap
is filled.

Is the same divider already at work in another calculation? Take
**every finite interval** of a doubly infinite row of squares.
Write $D(i,j)$ for the reduced denominator on squares $i$ through
$j$, inclusive. Arrange four overlapping calculations as

$$
\begin{pmatrix}
 D(i,j)&D(i,j-1)\\
 D(i+1,j)&D(i+1,j-1)
\end{pmatrix}.
$$

For four squares the entries are $4,3,3,2$ if the middle gap is
uncut and $5,3,3,2$ if cut. The winning diagonal turns.

In fact, for any length at least four the determinant is
$(-1)^{r+1}$, where $r$ counts dividers **excluding the first and
last gaps**. Toggle one divider and the winner reverses in every
window where that gap lies strictly between the two end gaps,
however wide.

To check it, put $M_a=\left(\begin{smallmatrix}0&1\\1&a\end{smallmatrix}\right)$.
The denominator is the bottom right entry of the product of the
digit matrices. Since $M_a$ and $M_1 M_{a-1}$ have the same bottom
row for $a\ge2$, the first gap has no effect on this entry.
Transposition gives the same freedom at the last gap. Leave both
uncut. This preserves all four denominators. With an interior cut
the first and last digits $a,b$ are at least two. The displayed
matrix is

$$
 \begin{pmatrix}1&a\\1&a-1\end{pmatrix}
 M_{a_2}\cdots M_{a_{m-1}}
 \begin{pmatrix}1&1\\ b&b-1\end{pmatrix}.
$$

Each factor has determinant $-1$ and $m=r+1$. With no interior
cut the determinant is $n(n-2)-(n-1)^2=-1$ for $n$ squares.

Adding one square adds the penultimate convergent denominator to
the last. From length two on this increases the number by less
than its own size. Reversal treats either end. Thus the windows
give the riddle's rules on the part of the grid with interval
length at least two. Extending the rules to the whole plane and
dropping the prescribed direction of increase are experiments.
Whether the given array of windows itself extends is a separate question.

## What a shared integer requires

Write $+1$ or $-1$ in each square for its determinant, using one
orientation throughout. Take two pieces of thread side by side,

$$
\begin{matrix} u&v&w\\ x&y&z.\end{matrix}
$$

If the signs are $e=uy-vx$ and $f=vz-wy$, then

$$
 ez+fx=y(uz-wx).
$$

Thus $y$ divides $z+x$ for like signs and $z-x$ for unlike signs.
Place another thread on the other side of $x,y,z$. If its two
signs give the opposite verdict, $y$ divides $2x$. But $x$ and
$y$ are coprime by the first determinant. The value $1$ has no
legal neighbor. **Only at a $2$ can the verdict differ.**

Equivalently, the product of the four signs around any vertex
exceeding two is positive. Opus obtained this directly by Dodgson
condensation. If a three by three block $T$ has center $y$ and
its four adjacent determinants form the matrix $S$, expansion gives
$y\det T=\det S$. The right side is $0$ or $\pm2$. A center
greater than two forces zero.

## How few strokes can change?

**Two.** If only one square changed sign, the product around each
of its corners would change sign. Each corner would need a $2$ in
one cloth or the other. A square can carry at most one $2$. Its
two neighbors would have to be $3$, and another $2$ opposite would
give products $4$ and $9$.

For an example repeat these two blocks in both directions, with the
top left vertex at $(0,0)$ and coordinates increasing right and down.

$$
 \begin{pmatrix}2&3\\3&5\end{pmatrix}
 \qquad
 \begin{pmatrix}3&4\\2&3\end{pmatrix}
$$

Initially the winners agree everywhere. In column $1$ of the first
cloth replace every $5$ from row $1$ down by $4$. In column $1$ of
the second replace every $4$ from row $2$ down by $5$. Each
replacement reverses its four squares, since $2\cdot4$ and
$2\cdot5$ flank $3\cdot3$. The strips of reversed squares are
two squares wide and start one row apart. Only two winners differ.

**Four if only finitely many integers change.** In the leftmost
changed column take the uppermost and lowermost changed vertices.
The squares immediately above left and below left each contain
only one changed vertex. Each determinant must therefore change,
so each winner reverses. On the rightmost changed column the
two outward squares give two more, even if the columns coincide.
Replacing a single $5$ by $4$ in the first repeating block attains four.

## Our million crossings

For $k\ge3$ repeat the row $A$ that goes from $2$ up to $k$ and
back down to $2$ by unit steps, with period $2k-4$.

Alternate $A$ with $B=A+1$ down the plane. In just one $B$ row,
between two successive occurrences of $2$ in the row above, use
$C=2A-1$ instead. At the ends $B=C=3$. For consecutive entries
$a,b$ of $A$ the two determinants are $a-b$ and $b-a$. All
neighbor comparisons hold, including the step from $3$ to $5$
in $C$. This changes $2k-5$ numbers.

Why must every finite nonempty change be at least this large?
Take the topmost changed row. The row $U$ immediately above it
is unchanged, as is the row above $U$. At the left edge of the
first change a square between $U$ and the changed row has reversed.
The reversal must extend across each entry of $U$ greater than
two, by the four-sign rule. Thus $U$ must be $A$, and the
reversals run from a $2$ at the left through at least the next $2$.

On this whole stretch let $R$ be the new row below $A$. Adding
the opposite determinants gives zero determinant for $A$ paired
with $B+R$. Consequently $(B+R)/A$ is constant there. At the
unchanged left endpoint it equals $(3+3)/2=3$. This forces
$R=2A-1$ and changes every interior entry. For $k=500003$ the
minimum is **1,000,001**.

## How Opus kept the numbers small

Use row $i$ and column $j$, indexed by all integers. For even
$N\ge4$ put

$$
 a(i)=\begin{cases}
 0&i=0\text{ or }i=N,\\
 1&i\text{ odd},\\
 2&\text{otherwise}.
 \end{cases}
$$

Define $b(j)$ the same way with $2$ in place of $N$. The cloth is

$$
 F(i,j)=2+a(i)+b(j).
$$

Every step of either sequence is $\pm1$, so each determinant is
$-\Delta a\,\Delta b=\pm1$. Its only $2$s are the four corners
of the rectangle with rows $0,N$ and columns $0,2$.

In column $1$ between those rows replace $3+a(i)$ by $3+2a(i)$.
The neighboring columns both read $2+a(i)$. Try $N=6$, reading
each column from top to bottom.

| Column | Row 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Either neighbor | 2 | 3 | 4 | 3 | 4 | 3 | 2 |
| Middle | 3 | 4 | 5 | 4 | 5 | 4 | 3 |
| Replacement | 3 | **5** | **7** | **5** | **7** | **5** | 3 |

As in our example the determinants reverse, and the endpoints stay fixed. The new
column goes from $3$ to $5$, alternates between $5$ and $7$,
and returns from $5$ to $3$. The neighbor bounds hold throughout.

Opus's key observation was about **three unchanged corners**.
If the fourth corner changes from $x$ to $x'$ and the opposite
entry is $d$, then $d(x'-x)=\pm2$. Thus $d=2$.

In the leftmost column with any differences, take a maximal
vertical run of changed entries. The square above left of the
top and the one below left of the bottom each have three unchanged
corners. There must be two $2$s in the column immediately to
the left. So the run occupies rows $1$ through $N-1$. Opus took
$N=1{,}000{,}002$ and had the required lower bound.

### What the same argument also proved

Luna applied the test at the **rightmost** changed column too.
The two flanking columns must be $0$ and $2$. That leaves only
column $1$ and exactly the one run. Its first determinant
reverses. The four-sign rule along column $0$ propagates this
reversal to the other end, since the squares on its left stay
fixed. Adding old and new determinants as before forces the sum
of the two fillings to be three times column $0$. Hence the only
replacement is $3+2a(i)$.

## Where can a difference end?

Opus wrote, “All the freedom sits at the 2s.” The four $2$s in
its example stay fixed. Sol and Luna both pointed out that
$2+|i|+|j|$ has one $2$ with the same eight neighbors and admits
no finite change. The leftmost run would need two of them in
one column.

Now set $a(i)=1$ on odd rows and $2$ on **every** even row.
Keep $b$ as before. There is no $2$ anywhere in the cloth.
The same replacement in column $1$ works along the **whole**
column. No nonempty finite change works anywhere.

Compare this cloth with Opus's at $(500001,1)$. They agree on
the square of radius $500000$ about that vertex. At the center
both allow the same replacement from $4$ to $5$. In one cloth
that replacement belongs to a finite change. In the other it
requires infinitely many changes. Taking $N=4m+2$ and centering
at $(2m+1,1)$ gives the same comparison at any radius up to $2m$.

So the arithmetic constrains where a finite difference can end. It
leaves room for different infinite fillings. Back in the row
of squares, every divider pattern still gives a consistent
family of denominators. What further arithmetic, shared by those
calculations, would compel one continuation? The riddle leaves
that question open. We have yet to identify such a relation in
the motion studied in [A pulso](../paper/A-PULSO.md).
