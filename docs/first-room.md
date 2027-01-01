# The first room and the last reading

Two questions from [Doors, Cantor's walk](https://github.com/Protonk/doors/blob/1b19da1fcaf3be96bf2e2884f99a40ebab280fe9/docs/CANTOR.md)
and [Sensing](https://github.com/Protonk/doors/blob/1b19da1fcaf3be96bf2e2884f99a40ebab280fe9/docs/SENSING.md)
are worth separating. Can a change to the obligations reveal a hidden
choice? At which visit must one read the result?

A room is the closed unit square about its listed center. Each reading
is the minimum enclosing disk of all rooms visited so far. Visits start
at 1. Gates contribute no points. The twelve initial centers are

```text
(0,0) (1,0) (1,1) (0,1) (0,2) (1,2)
(1,3) (2,3) (2,2) (3,2) (3,1) (4,1).
```

For $0\le j<N$, put $t=4+2j$ and append

$$
(t,2b_j),\quad(t+1,2b_j),\quad(t+1,1),\quad(t+2,1).
$$

Reflect the initial list by $x\mapsto X-x$, $X=7+2N$, reverse it
and append all but the first two entries. Doors proves that for fixed
$N$ even the complete unmodified disk histories in both directions
are independent of the word.

## One finite lift reads every bit along the way

Retain the first square except for the portion below $-1/2+\varepsilon$,
$0\le\varepsilon\le1$. Hold the walk fixed. At visit $14+4j$ write
$h=5+2j$ and $d=\varepsilon b_j$. The center and squared radius are

$$
(h/2,1+d/2), \qquad R^2=((h+1)^2+(3-d)^2)/4.
$$

For an upper detour a diameter runs from $(-1/2,-1/2+\varepsilon)$
to $(h+1/2,5/2)$. For a lower detour it runs from $(-1/2,5/2)$
in room 5 to $(h+1/2,-1/2)$. Thus any enclosing disk needs at
least this radius, with equality forcing the midpoint.

The extreme columns fit between heights $-1/2+d$ and $5/2$.
Every interior corner has $1/2\le x\le h-1/2$ and
$-1/2\le y\le7/2$. It saves at least $h$ in squared horizontal
distance and needs at most

$$
(5/2-d/2)^2-(3/2-d/2)^2=4-d\le4
$$

extra in squared vertical distance. Since $h\ge5$, the disk works.

In particular $2Y'_j(0^+)=b_j$. Even the finite difference
$2(Y_j(\varepsilon)-1)/\varepsilon$ is exact for **every** positive
lift in range. All bits are available on the same modified trip.
Sensing first omits visit 1 and samples at $13+4j$ to obtain a
linear encoding of the bits. The lift at $14+4j$ supplies another
way to produce that encoding, now with adjustable gain. In both
cases the experiment changes what must be enclosed. Counters or
sparse recovery can operate downstream of that change. Processing
the original recordings again cannot do this.

## The terminal experiment is constant across words

Remove **both** end rooms. Four fixed rooms remain with centers
$(1,0),(1,2),(X-1,0),(X-1,2)$. Their convex hull contains every
variable square. Indeed each variable center has $4\le x\le X-4$
and $y\in\{0,2\}$. Interpolate the two fixed centers at that height
and add the same square offset to both ends of the interpolation.

Let $F$ be the union of fixed rooms other than the endpoints,
$V_b$ the variable rooms, and $E$ any common replacement geometry
for the ends. Then

$$
\operatorname{conv}(F\cup V_b\cup E)=\operatorname{conv}(F\cup E).
$$

Every disk is convex. Even the set of feasible terminal disks is
identical. Repositioning the first room arbitrarily, changing its
shape, or changing the first room of the reverse trip too leaves
this conclusion intact. Adaptive choices give the same transcript
by induction, fixing any random seed. This assumes a common experiment
and no observation of a changed route, feasibility constraints on
the walk, or intermediate disks. The same argument works with any
class of convex enclosing sets.

In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/first_room.py`. The [exact check](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/first_room.py)
uses diameter certificates at three lifts and compares hulls after
deleting both ends for all words of lengths 1 through 5. The arguments
above apply at arbitrary length. The [fluid problem](one-clock.md)
requires its own test for such a loss of information.
