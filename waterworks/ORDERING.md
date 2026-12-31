# Which donor reached the other half?

Three columns of water stand side by side. Each has the same
distribution of sideways speeds. In the first two the water also
runs right at those speeds. In the third it runs left. After one
step, does it matter which speeds were nearest the middle of the depth?

~~~sh
cd waterworks
dune exec ./ordering.exe
dune exec ./ordering.exe -- --scan
dune exec ./pushes.exe
dune exec ./pushes.exe -- 96 8 480
~~~

## Exchange neighbours

Use nine unit squares, a metre deep, with eight equal slabs.
Give every cell the following $y$ velocities in m/s from the surface
down, dividing all entries by four.

| Water | First quarter | Second | Third | Fourth |
| --- | --- | --- | --- | --- |
| A | 5, 7 | 7, 5 | 1, 3 | 3, 1 |
| B | 7, 5 | 5, 7 | 3, 1 | 1, 3 |

Write $v$ for a slab speed and set $u=v,v,-v$ in successive columns.
At every face the quarter totals of volume and transverse momentum
transferred agree between A and B. Any sum of a function of $v$ in a
quarter agrees. The work from rest on the whole grid is $189/16$ per
water density. Reflection within each half makes the first moment
about its centre zero.

Take one joint step without damping. At the centre both $y$ faces
cancel. No water crosses its right face. Incoming water from
the left already has the receiving slab's $v$. In units of the old
slab thickness the new thickness is $1+rv$, where $r=\Delta t/\Delta x$.
The [Lean calculation](../examples/Water/Ordering.lean) starts at these
fluxes. The [experiment](ordering.ml) checks every internal transfer
before reading the actual [overlaps](basin.ml).

At $r=1/16$, the first four provisional slabs occupy $35/8$ units.
The upper half now occupies $17/4$. The extra $1/8$ belongs to the
last upper slab and moves into the lower half when we restore equal
thickness. It travels at $5/4$ in A and $7/4$ in B. The new upper
speeds are $411/272$ and $407/272$ m/s. Their difference **1/68 m/s**
survives subdividing the same bands into 16, 32 and 64 slabs.

The geometric top half already contains this difference before
remapping. Calling the first four provisional slabs the top half
would put the cut at the wrong depth.

## Remember the nearest donor

Use 128 slabs. In the top quarter repeat $5,5,7,7$ eight times,
then reverse the quarter to form the next one. Use $1,1,3,3$
similarly below. Divide by four as before. Change only the order
of the second and third speeds from each end of the upper half.
The first donor at the midpoint is now identical in both runs.

For $0\le r\le 1/16$ the excess is $32r$ in old slab units. The
nearest donor can supply $1+5r/4$. Thus the second donor enters
exactly when $123r>4$. Its speed differs by $1/2$. No third donor is
needed. The upper velocity difference is

$$
\frac{\max(0,123r-4)}{512(1+r)}\ \mathrm{m/s}.
$$

The scan asks whether slab 62 reaches 64, numbering from zero.
The nearest binary64 number to $4/123$ is slightly larger. At its
predecessor, itself and its successor, $123r-4$ in units of
$2^{-57}$ is exactly $-62,61,184$. The ordinary floating-point
calculation rounded the layer thicknesses, accumulated the
boundaries and missed both positive cases. On our machine it
included that donor from 563 through 189 floating-point steps
**below** the rounded threshold, then again from 720 steps above it.
The velocity errors are tiny. Checking just the velocities misses
the changes of identity. Repeat the scan to find the switching
points on your machine.

## Match the work of two pushes

Start with still water at 1.12 m over a 10 × 5 m bed with uniform
glaze. Give each cell the exact average of the horizontal kick

$$
(0.25\sin X\cos Y,-0.125\cos X\sin Y)\ \mathrm{m/s},
\quad X=\pi x/10,\quad Y=\pi y/5.
$$

Multiply it by one of three depth profiles. The base weight $w$
is $1+b$ on the upper half and $1-b$ below, $b=\sqrt 2-1$.
The other two use

$$
w\pm(7\cos(7z)+9\cos(9z))/32,\qquad 0\le z\le\pi/2.
$$

The [proof](../examples/Water/Pushes.lean) shows that the two signs
have positive weights, equal work from rest and the same initial
half contact on any even grid. All three give the same linear
and angular impulse on a given grid. At eight slabs the two signs
cost more work than the base. At two and four slabs all three
preparations coincide. The tests compare the signs on each grid.
Projection changes the energy retained across grids.

In [the trial](pushes.ml) fix the water interval at 1/240 s. With
eight slabs on 48 × 24 cells and a common face speed of 4 m/s,
compare the upper $x$ momentum per area and density after the first
step. The largest difference between the two preparations is
below $10^{-15}$ m²/s for the first four donor labels,
$1.1\times10^{-8}$ for the upper recipients and
$9.2\times10^{-5}$ after damping. With sixteen slabs and local
speeds the donor totals already differ by $3.6\times10^{-8}$.
A local speed bound can respond to a difference hidden from the halves.

Branch onto a fresh free hoop from rest for 1/120 s at each date.
At 0.25 s the speed gap, minus preparation less plus preparation,
is +74.49 µrad/s on this eight-slab grid with local speeds.
Disabling damping leaves −0.148 µrad/s. Refitting from the two halves
once after the first interval reduces the damped gap to +5.01 µrad/s.

| 96 × 48 grid, 8 slabs | 240 Hz | 480 Hz |
| --- | ---: | ---: |
| Keep the full profile | +71.94 | +71.94 |
| Refit after one step | +4.84 | +2.45 |
| Refit at 1/240 s | +4.84 | +4.84 |

Changing the clock can silently change the experiment. An edit after
one step happens twice as early at 480 Hz. Hold its date fixed to
ask about the effect of smaller steps alone.

## Start without the first crossing

The original kick has zero continuous divergence. The mass flux uses
centred differences. On a grid of $N$ columns and $N/2$ rows the
two sine waves pick up factors $2\sin(\pi/N)$ and $\sin(2\pi/N)$.
Multiply the $x$ velocity alone by $\cos(\pi/N)$ and they cancel.
[Launch](../examples/Water/Launch.lean) proves this for each slab on
the first flat step, including the walls. It also predicts the signed
midpoint displacement of the original kick. Check both at every cell.

~~~sh
cd waterworks
dune exec ./pushes.exe -- --balanced
dune exec ./pushes.exe -- --balanced 96 8 240
~~~

Keep all eight slabs and use 4 m/s on every face at 240 Hz. On the
48 × 24 grid the greatest measured first displacement falls from
$1.6\times10^{-7}$ m to zero. The two signs now agree in both upper
momentum components to within $6\times10^{-17}$ m²/s before damping.

| Corrected kick | First free reading, damping off | After 0.25 s, off | After 0.25 s, on |
| --- | ---: | ---: | ---: |
| 48 × 24 | 0 | −0.14620 | +74.15632 |
| 96 × 48 | $<10^{-10}$ | −0.14511 | +71.80498 |

Entries are gaps in µrad/s. The first reading follows one water
step. The later gap survives removing the initial crossing, even
without damping. Damping changes its sign and greatly increases
its size. Only the two signs **within** a kick are matched. On the
48 × 24 grid the correction reduces initial work per density from
0.66722 to 0.66493 m⁵/s² and angular impulse per density from
18.04474 to 18.02543 m⁵/s.
