# What can a second pool tell us?

Two preparations have the same depth and the same average currents in
both halves of every cell. Give them a quarter second of free
motion, then release an identical hoop into each. **Even which
hoop spins faster than Freeboard's depends on the preparation.**

Try the two experiments from the repository root. The first needs
OCaml and Dune. The second also runs Deno against this checkout.

~~~sh
cd waterworks
dune exec ./layers.exe
dune exec ./layers.exe -- 192 8 240
dune exec ./basin_reference_test.exe -- --layers
~~~

The [sealed basin](basin.mli) keeps a horizontal velocity and
a dye mass in every slab. Increase the number of slabs independently
of the water clock and horizontal grid. The [hoop](rotor.mli)
takes one contact on a copy. Neither the browser nor the release
worker calls this solver.

## Start with a current the halves miss

In the [column experiment](DEPTH.md) the seventh and ninth
cosines cancel in every quarter at release. Spread that current
over a 10 × 5 m pool, depth 1.12 m. Write $X=\pi x/10$ and
$Y=\pi y/5$, measuring right and down. Use the cell and slab
averages of

$$
(u,v)=0.05(7\cos(7z)+9\cos(9z))
(\sin X\cos Y,-\tfrac12\cos X\sin Y)\ \mathrm{m/s}.
$$

The initial horizontal field has zero divergence and meets the
walls tangentially. The [release](layers.ml) checks the vanishing
averages on two and four slabs and sets them to exact zero. Put
1 mg of passive dye uniformly in the upper half of the water over
$[6.25,7.5]\times[1.25,2.5]$ m. All grids meet its edges.
Use the ordinary tile damping everywhere.

Sum the actual transfers across $x=7.5$ m in each direction over
0.25 s. Count repeated crossings. Read the mass of dye east of
the line at the end. Check both final amounts against their
signed transfers, and check that the whole pool still contains
56 m³ and 1 mg. The program also reports the dye in the lower
half, wherever it is horizontally.

| 48 × 24 at 120 Hz | East (L) | West (L) | Dye east (µg) | Free hoop (rad/s) |
| --- | ---: | ---: | ---: | ---: |
| 2 or 4 slabs | 0 | 0 | 0 | 0 |
| 8 | 55.618 | 54.048 | 6.3859 | −0.00023925 |
| 16 | 55.786 | 53.936 | 6.4027 | −0.00023909 |
| 8, refit once | 3.761 | 3.549 | 0.4171 | −0.00003145 |
| 8, refit each step | 3.761 | 3.549 | 0.4171 | −0.00003145 |
| 8, reverse the current | 55.618 | 54.048 | 6.7283 | +0.00023925 |

A single refit after the first accepted step replaces each velocity
profile by two cosines with the same half averages. It removes 1.022
m⁵/s² of kinetic energy per water density here. The dye stays in
its slabs at the refit. At the deadline only about one fifteenth
as much has reached the east side. Reversing the initial motion
reflects the water across the horizontal midline. The dyed square
stays in place, so the two doses need not agree.

Each contact uses the [eight Freeboard beads](../site/freeboard/hoop.js)
at angle zero, initially at rest, for 1/120 s. The table uses the
ordinary half weights. Repeat on another copy with the smooth weight
from [Depth](DEPTH.md). Its small signal changes sign between six
and eight slabs. At eight slabs a refit after the first step takes
this reading from $-1.04\times10^{-8}$ to $-3.16\times10^{-5}$ rad/s.
The exact zero for the isolated column has no such guarantee here.

**Vary one input at a time.** The arguments to `layers.exe` are
width in cells (a multiple of eight, at least 48), even slab count
and requested Hz (a multiple of four). Each row keeps the full
profile and uses the positive preparation. The solver may subdivide
any interval to meet its water budget.

| Width | Slabs | Hz | Accepted steps | East (L) | Dye east (µg) | Free hoop (rad/s) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 48 | 8 | 120 | 30 | 55.618 | 6.3859 | −0.00023925 |
| 48 | 8 | 240 | 60 | 54.948 | 6.3027 | −0.00023926 |
| 96 | 8 | 240 | 60 | 55.091 | 6.3177 | −0.00023098 |
| 192 | 8 | 240 | 60 | 55.157 | 6.3254 | −0.00023018 |
| 192 | 16 | 240 | 60 | 55.330 | 6.3437 | −0.00023007 |
| 192 | 32 | 240 | 60 | 55.553 | 6.3499 | −0.00023005 |

## Start with a current every grid sees

Start one metre deep with opposite rotations in the two halves.
Measure each cell centre $(x,y)$ in metres from the pool centre.
Give the upper half velocity $(-y,x)/4$ in m/s out to radius 2 m.
From there to 2.4 m multiply by $\cos^2(\pi(r-2)/0.8)$. Leave
the rest still. Reverse the velocity in the lower half.

Use 192 × 96 cells, Freeboard's worn tile and 60 accepted water
steps of 1/240 s. Branch at 0.25 s. Try a free contact from rest
and a powered contact at $\pi/3$ rad/s. Each lasts 1/120 s.

Give the [JavaScript pools](basin_reference.js) the same five
fields. In [OCaml](basin_reference_test.ml) try two releases from
those data. One keeps velocity constant within each half. The other
fits the first and third cosines **at release only**. Both begin
with the same half averages, checked in every cell. Let each run
keep its own profile thereafter.

| Water | Free speed, uniform halves (rad/s) | Free speed, initial fit (rad/s) |
| --- | ---: | ---: |
| Ordinary Freeboard | 0.00994625 | 0.00994625 |
| Four faces with fitted stress | 0.01007455 | 0.01007455 |
| Four faces with constant halves, JS and OCaml | 0.01015396 | 0.01015396 |
| Basin, 4 slabs | 0.00986837 | 0.00998160 |
| Basin, 8 slabs | 0.00975437 | 0.00996836 |
| Basin, 16 slabs | 0.00972280 | 0.00996645 |

The first three rows repeat a single reading each. Those solvers
receive identical data for the two columns. At eight and sixteen
slabs the finer pool can put the ordinary answer on either side.
Choosing how to fill in a snapshot can change the conclusion.
For a wave made by a hand, start all runs **before the gesture**.

Reverse the current and keep the motor turning the same way.
With eight slabs initialized with uniform halves the motor does +0.217650 work at the
shaft while the water loses 0.009834 in kinetic energy. For the
original sign both work readings are positive, +0.181246 at the
shaft and +0.023489 in the water. Work is per unit water density
in m⁵/s². The free contact checks the change of angular momentum
against the impulse on the water. The [rotor tests](rotor_test.ml)
also check the work against the actual change in kinetic energy.

## What do the checks establish?

* [Basin](basin.ml) computes all four faces on the entering water.
  A shared speed bound in each direction covers all slabs. Pressure
  is hydrostatic. The same donor carries water, transverse momentum
  and dye. Sum the wall impulses separately. Restore equal thickness
  by overlap once, then damp the depth modes. The optional refit
  happens last. Dye has no explicit diffusion. Averaging incoming
  water and remapping slabs can still smear a dye boundary.
* [Lean](../examples/Water/Basin.lean) bounds gross departures in
  real arithmetic. With the stated speed bounds and joint Courant
  number at most 0.76, at least 24% of each donor remains before
  arrivals. The overlap sum preserves each donor's payload over a
  covering partition. [Tests](basin_test.ml) check the implementation,
  axis exchange, wall impulses, transverse moment and dye balance.
* [The comparison](basin_reference_test.ml) checks all 18,432 cells
  against JavaScript [JointSlabs](joint.js), including both velocities
  and both dye masses. It checks each internal transfer and the wall
  reactions over three short steps. A separate 1/120 s interval
  splits into the same two accepted steps. With eight slabs, a central
  collision matches the [strip](../site/freeboard/strip.js) with and
  without refitting. Freeboard uses alternating sweeps
  and a fitted normal stress. Its corner depth after the three short
  steps differs by about 0.36 mm.

These checks use hydrostatic pressure and a sealed pool. They omit
the hand and a continuous rotor history. The [live contest](CONTEST.md)
adds both and opens the rim. A stable sign on several grids can
still be wrong, as in the [column control](DEPTH.md#can-four-grids-be-wrong-together).
