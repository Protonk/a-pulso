# Which counts help with the proof?

We checked the [paper](../paper/A-PULSO.md) at
[754bef8](https://github.com/Protonk/a-pulso/commit/754bef823e5010e240b9171c099cb9590d4104f2).
The links in the paper identify counts a reader can reproduce from
the equations. Two further calculations below use other OEIS entries
to check the argument. Both are hand calculations outside Lean.

| Step | What to count | What the count checks |
| --- | --- | --- |
| §1.5.3 | [Points at radius $r$](https://oeis.org/A046109) and [record radii](https://oeis.org/A088959) | Remove the two vertical points and halve. Five directions already fit at $r=5$, giving $D=10$ in the [terminal test](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/terminal.py). |
| §1.7.14 | [Walks](https://oeis.org/A001700) and [returns to zero](https://oeis.org/A033184) | Both starting signs contribute. The ten walks at order four reduce to five absolute paths with multiplicities $1,1,2,2,4$. |
| §§1.13.7, 1.26.2 | [Cube shells](https://oeis.org/A010014) and [spheres](https://oeis.org/A005875) | The first cube shell spans three squared lengths. At fixed output the difference must also have the right parity in each coordinate. |
| §1.19.24 | [Pentagonal numbers](https://oeis.org/A000326) | At width five, symmetry leaves 51 entries. The invertible block permits retaining 38. Recovering them from the prescribed readings is a separate problem. |
| §1.23.3 | [Highest coefficients](https://oeis.org/A010792) | At $k=2$ the top coefficient is 40, while $P_4(1)=41$. Freezing the shear when differentiating would give 36 for the top coefficient. |
| §§1.29.3, 1.29.8 | [Primitive hypotenuses](https://oeis.org/A008846) and [points at squared length $D$](https://oeis.org/A004018) | The reduced trace denominator is the maximum sheet count at that output. The count of eligible points also depends on $D$. |
| §1.31.6 | [Vandermonde determinants on squares](https://oeis.org/A202768) | One row per opposite pair. Divide each derivative column by its leading coefficient before comparing determinants. |

## Can the next kernel disappear with all the earlier ones?

Use the backward lag variable and kernels $F_k$ of
[the one-clock calculation](transfer-kernels.md). Its polynomial $P$
has roots only at the exponents of $F_0,\ldots,F_{2j-2}$. The
[example](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/one_clock.py) checks $P(d/dx)F_{2j}\ne0$
for $j=1,2,3$. One walk gives this for **every** $j\ge1$.

Take the Laplace transform in the lag $x$, extending the recursion
to $x\ge0$. Each new row $m$ shifts the preceding transform from
$s$ to $s-1$ and multiplies it by $1/(2(s+m^2))$. Thus a walk
$m_0=1,\ldots,m_{2j}=\pm1$ contributes

$$
 4^{-j}\prod_{i=0}^{2j}\frac{1}{s-r_i},
 \qquad r_i=2j-i-m_i^2 .
$$

At step $i$, $|m_i|\le1+\min(i,2j-i)$. Substitution gives a lower
bound for $r_i$ decreasing up to $i=j$ and increasing thereafter.
Only the walk up to $j+1$ and straight back to $1$ attains its
minimum $-(j^2+j+1)$. The magnitudes $1,3,7,13,\ldots$ are
[A002061](https://oeis.org/A002061) at $j+1$. This simple pole has
one contributor and lies below every earlier pole. Its exponential
therefore survives $P(d/dx)$. This settles the finite construction.
Whether all the measurements together determine a profile remains open.

For a second check, include one denominator factor for each possible
$(i,|m_i|)$, retaining repetitions of the same rate at different steps.
At step $i$ there are $1+\lfloor(1+\min(i,2j-i))/2\rfloor$ choices by
parity. Summing gives $\binom{j+3}{2}-2$, beginning $1,4,8,13,19$
([A034856](https://oeis.org/A034856)). For each rate $r$ appearing $b$
times, look for the keys $(r,0),\ldots,(r,b-1)$ in the corresponding
dictionary from `kernels(16)` in the example. All are present through
$j=15$. Does every pole keep its full multiplicity when several walks
reach it?

## Can the missing fraction be sharp at arbitrarily long chains?

In §1.29.8 take $k=(2,1)$ and $D=5^j$. The count of all points
divided by four, [A002654](https://oeis.org/A002654), suggests
$j+1$. We can recover it and the missing fraction together.

Write $N_j=r_2(5^j)$. For $j\ge1$, reducing $x^2+y^2=5^j$ modulo
five gives $y\equiv\pm2x$. Each of these two lattices is a rotated
copy of the square lattice scaled by $\sqrt5$. For $y\equiv-2x$
the orthogonal basis is $(2,1),(-1,2)$ by §1.29.3. Reflect across
the horizontal axis for the other lattice. Their intersection is
$5\mathbb Z^2$. Thus $N_0=4$, $N_1=8$ and
$N_j=2N_{j-1}-N_{j-2}$ for $j\ge2$, giving $N_j=4(j+1)$.

A quarter turn preserves each lattice and exchanges the two
parity patterns. Hence $2(j+1)$ ordered differences qualify.
Reflection sends $(x,y)$ to $(3x+4y,4x-3y)/5$. It preserves
parity whenever integral, precisely on $y\equiv-2x$. This leaves
$N_{j-1}/2=2j$ returns for $j\ge1$ and none for $j=0$. Exactly
two differences are lost for every $j$, attaining $1/(j+1)$.
Direct enumeration agrees through $j=10$. The count alone leaves
the signed sum of the unpaired contributions undetermined.
