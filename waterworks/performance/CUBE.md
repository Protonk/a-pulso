# How many decisions can the upper cell forget?

Start at the exact tie in [Two colours, two futures](../LABELS.md#two-colours-two-futures).
Scale each cell to one unit. P fills the upper cell, Q the lower.
An E step stretches the top by 3/2 and the bottom by 1/2. M
interchanges those factors. Supply or withdraw labelled water
at fixed concentration and restore equal widths after each step.
These are prescribed deformations. They need no momentum solver.

Number the decisions from zero. Set bit $i$ for M on decision $i$.
Each word is a distinct ordered history. Compare retaining the
pieces with making each new recipient homogeneous. The latter is
the deliberately destructive control. Neither timing method
changes the chosen rule.

## An integer interface

For the ordered run put $h=2^i$ and let $x$ measure the interface
from the surface in those units. Initially both are one. Read
$\min(h,x)$ at the end. For the next step double the ruler.

| Position before the step | E gives | M gives |
| --- | ---: | ---: |
| $x \le h$ | $3x$ | $x$ |
| $x > h$ | $x+2h$ | $3x-2h$ |

Keep the full interface at an intermediate date. Capping a prefix
at $h$ loses P from the lower cell. Starting with E and continuing
with M exposes the error. The true upper cell is still full.
Capping after E would leave only half of it filled with P after M.

[Lean](../../examples/Water/Cube.lean) connects this update to
the earlier stretch and overlap formulas. An adjacent M followed
by E leaves the interface at least as high in the water as E
followed by M. Later steps preserve the inequality. Thus putting
all $k$ M decisions first minimizes the final upper reading over
words of length $n$ with that many M decisions. The minimum is

$$
\min\left(1,\frac{3^{n-k}}{2^n}\right).
$$

This bound needs no logarithm or rounding. It compares two powers.
At eight decisions two edits can never lower the reading. Three
can, with MMMEEEEE giving $243/256$. At sixteen decisions the
first possible drop takes six edits and gives $59049/65536$.

## Which interactions are real?

On the Boolean cube let $F(T)$ be the upper amount with M at
exactly the positions in $T$. Its multilinear extension has
coefficients

$$
c_S=\sum_{T\subseteq S}(-1)^{|S|-|T|} F(T).
$$

This is the Taylor expansion of a finite multilinear polynomial
about the all-E vertex. For a requested word $W$ the exact answer
is $\sum_{S\subseteq W} c_S$. The coefficients can be negative
or exceed one. They measure interactions between edits. They
are not volumes. There is no probability model for the decisions.

Lean's threshold theorem works in both directions. For $0\le k\le n$
all nonconstant coefficients through order $k$ vanish if and only
if $3^{n-k}\ge 2^n$. In that case all words with at most $k$ edits
read one. At the first possible drop, every proper subset of the
M-first edit still reads one, so its coefficient is exactly the
drop with its sign. This gives $-13/256$ at order three of eight
and $-6487/65536$ at order six of sixteen. Higher orders can
survive. Cutting the expansion at the first signal would be wrong.

| Decisions | Nonzero ordered coefficients at orders 0 through n |
| --- | --- |
| 8 | 1, 0, 0, 7, 35, 49, 28, 8, 1 |
| 16 | 1, 0, 0, 0, 0, 0, 525, 3249, 6435, 8191, 7483, 4368, 1820, 560, 120, 16, 1 |

The highest coefficients are $-330/256$ and $6526224/65536$.
In the homogeneous control the two P numerators always differ by
one. The upper numerator doubles under E and doubles less one under
M. The reading is $1-\sum_{i\in W}2^{-i-1}$, exactly linear.

## What a port has to keep

[The native experiment](cube.ml) checks every word at 8 and 16
decisions by explicitly splitting the labelled pieces. It verifies
each prefix against the integer update, checks the minimum at each
depth, transforms and inverts the tables and independently replays
each vertex by summing over its subsets.

The three timed methods answer the ordered question. Direct starts
from the tie. Prefix keeps an array of full interface positions at
depth $n/2$, then executes the remaining bits. Full stores a final
numerator for each word. Both tables grow in place by extending
each prefix once with E and once with M. Neither reuses a reading
across different starting states.

The timed OCaml arrays use one 64-bit word per integer plus one
header word per array. At 16 decisions the final numerator can
reach 65536 and the interface 131072. A 16-bit lane fails even
before considering signed difference tables or overlap products.
Use sufficiently wide intermediates. The native checks are bounded
to these two sizes. Lean uses unbounded arithmetic.
