# What would a hoop feel after a quarter second?

Two currents have zero mean in every quarter of a water column.
Wait 0.25 s. The [Freeboard contact](../site/freeboard/hoop.js)
now reads opposite velocities. A second contact, with the same
average weight on each half, still reads zero.

From the repository root, run the calculation and its checks.

```sh
cd waterworks
dune exec ./depth.exe
dune exec ./column_test.exe
```

[The experiment](depth.ml) holds one column at depth 1.12 m.
It reads one horizontal component without pushing. There is no
horizontal transport, moving axle or spill. The reading is the
local velocity that would enter a contact calculation.

## Keep the contact fixed

Let $z$ run from zero at the surface to $\pi/2$ at the bed. Give
the column velocity $q(7\cos(7z)+9\cos(9z))$ with $q=\pm0.05$ m/s.
Its integral from the surface is $q(\sin(7z)+\sin(9z))$, zero
at every quarter boundary. Two or four equal slabs initialized
with exact averages cannot tell the preparations apart.

Use the [strip's damping](../examples/freeboard/stress.md#keep-more-of-the-initial-current).
Mode $k$ decays by $e^{-k^2T}$. At this depth 30 waits of 1/120 s
give $T=0.09\times0.25=0.0225$. The ninth mode fades faster.
Write $a=q(e^{-81T}-e^{-49T})$. The mean is $m=2a/\pi$ and the
half-difference of the upper and lower velocities is $s=bm$,
where $b=\sqrt{2}-1$. Freeboard weights the halves by $1+b$ and
$1-b$, so it reads $m+bs=(1+b^2)m$.

For positive $q$ this gives **−0.006355311 m/s**. Reversing $q$
reverses the reading. Any one prediction based only on those
initial quarter averages must miss at least one case by at least
$|m+bs|$. Eight and sixteen slabs retain both modes and recover
the reading to roundoff.

The smooth weight $(\pi/2)\cos z$ has the same two half averages.
It selects the first cosine, absent throughout this motion.
[The Lean proof](../examples/Water/DepthProbe.lean) establishes
these integral identities and signs for real profiles.
[The OCaml column](column.ml) stores slab averages and damps the
first $n$ odd modes on $n$ equal slabs. It reads the smooth contact
by averaging products of slab velocities and slab weights.

## Refit the same water once

Replace the eight velocities by averages of the first and third
cosines fitted to the two halves. Compare at the same deadline
with $q=0.05$ m/s. The last column sums energy changes from
refitting alone, per unit mass.

| Refit after wait | Freeboard (m/s) | Smooth (m/s) | Refit (J/kg) |
| --- | ---: | ---: | ---: |
| Never | −0.006355311 | 0 | 0 |
| At release | 0 | 0 | −0.064845558 |
| 1 | −0.000834110 | −0.000875524 | −0.058562734 |
| 15 | −0.006423932 | −0.006742884 | −0.014908997 |
| 30 | −0.006355311 | −0.006670856 | −0.003871316 |
| Every wait | −0.000834110 | −0.000875524 | −0.058562734 |

**Refit at the deadline.** The two halves still give exactly the
same Freeboard reading. Since $s=bm$, the fitted third coefficient
vanishes and the first is $a$. This replacement creates a smooth
signal immediately, with no further motion. For $n$ slabs it is
$(\pi a/4)(\sin x/x)^2$, where $x=\pi/(4n)$. The factor comes
from averaging both cosines across each slab.

An earlier refit changes the remaining decay to that of the first
mode. Further refits preserve that mode, which explains why the
first wait and every wait agree here. A refit can also add energy.
Refitting eight slabs moving uniformly at 1 m/s adds 0.063627 J/kg.

## Check the work separately

[The tests](column_test.ml) apply a mean increment $d=0.005$ m/s
after the hold. With weights $w$ of mean one, add $dw$ to the slab
velocities $u$. The signed work per unit mass must equal the change
in $\langle u^2\rangle/2$, namely
$d\langle wu\rangle+d^2\langle w^2\rangle/2$. The same positive
push brakes one preparation and accelerates the other under the
Freeboard weights.

A final control uses $q(3\cos(3z)+5\cos(5z))$ on four slabs.
The halves change during the wait while both contacts read zero.
A silent contact alone cannot tell us which profile survived.

## Can four grids be wrong together?

Compare $0.63\cos(63z)$ with $-0.01\cos z$. On grids of 2, 4, 8
and 16 slabs every boundary satisfies $\sin(63z)=-\sin z$.
The initial slab averages agree on all four grids. All four damp
the fast profile as if it were the slow one. With 32 slabs the
retained modes include 63. At 0.25 s the fast contribution has
fallen below $10^{-12}$ m/s, while the slow reading still exceeds
0.007 m/s in magnitude. The test uses a known preparation to catch
an error that comparing successive grids alone could miss.
