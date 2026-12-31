# Did this piece cross?

[Exchange two speeds](ORDERING.md#remember-the-nearest-donor)
in a column of 128 slabs. Can we tell a misplaced boundary from
forgetting the order of two pieces?

~~~sh
lake build Water.Ordering Water.Labels
cd waterworks
dune exec ./labels.exe
~~~

## Lay a ruler along the stack

Use old slab thicknesses as units, increasing downwards. Set
$r=R/q$ between $1/31$ and $2/61$. After the incoming flux the
provisional donor width at the centre is $1+rv$. The new equal
width is $H=1+r$. Multiplying by $4q$ gives integers $4q+R(4v)$
and $4(q+R)$.

The [integer check](labels.ml) keeps the unsent donor width and
the remaining room in a recipient. Emit the smaller amount.
At equality advance both. Even with $q=2^{57}$ these remainders
fit in signed 64 bits. The full column would overflow. Reconstruct
each of the 128 donor and 128 recipient totals from the pieces.

Use the same stored input in [Basin](basin.ml) and record every
positive overlap at the centre before damping. On our run the two
methods disagreed on the set of pairs at 1,128 of the 2,049 nearby
binary64 inputs in **each** preparation. Compared with the ruler,
A missed 1,128 pieces and added 949. B missed 1,128 and added 986.
These counts in a deliberately hostile interval say little about
how frequently this happens during play. The test prints the
machine-dependent counts and asserts the integer checks. It
leaves the floating solver unchanged.

## Two colours, two futures

Mark provisional donors 62 and 63 with separate labels P and Q
at unit concentration. Number from zero. In the two recipients
adjoining the midpoint the interface between P and Q lands at
$d=(123r-4)/4$ relative to that midpoint. Write $d_+=\max(0,d)$
and $d_-=\max(0,-d)$.

| Recipient | P | Q |
| --- | ---: | ---: |
| 63 | $H-d_-$ | $d_-$ |
| 64 | $d_+$ | $H-d_+$ |

These are local amounts. P and Q can extend beyond these two cells.
Swapping labels can preserve a sum of squared concentrations.
Check which label arrives in which recipient.

In a consultation about the crossing, Opus suggested an integer
ruler and a second, prescribed deformation. Run both branches
from the same two cells. In E, expand cell 63 to $3H/2$ and
contract 64 to $H/2$. In M, reverse these factors. Supply or
withdraw water **with its labels** at fixed concentrations. Both
branches keep the outer endpoints fixed. Restore equal widths
again. This is a transport control. No velocity law predicts the
second step.

If each first recipient was made homogeneous, E leaves cell 63
unchanged and M leaves 64 unchanged. The other cell has P amount
$127r/8$ and Q amount $1-119r/8$ in either case. Now repeat with
the pieces still in vertical order. Stretch each piece within its
cell by the same factor and cut again. Both methods have the same
supplied amounts of each label. **How much extra P is in cell 63
when order survives?**

| Inflow | E | M |
| --- | ---: | ---: |
| $r<4/123$ | $d_-$ | 0 |
| $r=4/123$ | 0 | 0 |
| $r>4/123$ | 0 | $d_+$ |

[Lean](../examples/Water/Labels.lean) proves both tables and the
two-way test throughout this interval. OCaml splits the pieces
again with half-sized integer units. A single branch can be silent
on an entire side of the event.

## Which input do we mean?

For the predecessor, nearest stored value and successor of $4/123$,
the two extra P readings in units of $1/(4\cdot2^{57})$ are
$(62,0)$, $(0,61)$ and $(0,184)$. The exact rational gives $(0,0)$.
If the stored value represents an unknown input rounded within half
a spacing, the central interval contains **both** sides. Each adjacent
interval decides the side. Lean proves the inequalities under that
rounding hypothesis. It makes no claim about the accumulated error
of a floating-point remap.
