# Which stripes survive a crossing?

Give a solver the whole flow once. Ask for the mean current in each
row after the water has travelled half a cell. Then change the time
of the reading without giving the solver the flow again.

Run the [OCaml experiment](stripes.ml) from the repository root.

~~~sh
cd waterworks
dune exec ./stripes.exe
dune exec ./stripe_test.exe
~~~

The [proofs](../examples/Water/Stripes.lean) cover the periodic
balance, the alternating projection, the signed counts and the
limits on prediction. The [numerical trials](stripe.ml) advance
all the rows and check them against independent calculations.
The [four-cell experiment](TURN.md) uses mirrors and measures a
momentum transfer at release. Here a periodic flow lets us check
later readings exactly.

## Slide a row

Use a periodic rectangle four cells wide and eight tall, with
$\Delta=1$ m, row centres $y=j\Delta$ and flat depth $H=0.102$ m.
There are 3.264 m³ of water. Set $v=V=0.20$ m/s and choose
$u_0(y)$ independent of $x$, with velocity scale $U=0.05$ m/s.
Use inviscid shallow water over a flat bed. There is no pressure
gradient, drag or forcing. The exact solution is

$$
u(y,t)=u_0(y-Vt),\qquad v=V,\qquad h=H.
$$

Each parcel keeps its velocity. Take the whole periodic width as
one row. Moving sideways within it never counts as leaving it.
A horizontal stripe slides one row in 5 s. Write $\tau=Vt/\Delta$
and let $a_j$ be row $j$'s mean horizontal velocity divided by $U$.
Our dimensionless reading is

$$
A=\frac18\sum_{j=0}^7(-1)^j a_j.
$$

An independent dye stripe varying only in $y$ moves with $V$.
It can check the translation clock. It cannot detect a change
of $u_0$.

## Keep a slope or rebuild it?

Two visits with Opus 5.6 suggested different things to remember.
The first proposal records how much water and sideways momentum
have reached each face by a given time, counting each parcel at
its first exit. The second advances a slope in each cell. Try the
slope first with $u_0(y)=U\sin(\pi y/\Delta)$. All row means start
at zero. Direct integration gives $A=-(2/\pi)\sin(\pi\tau)$.

Project $u/U$ by least squares onto $a_j+b_j\xi$ in each cell, where
$\xi=2(y/\Delta-j)$. With the outgoing face value $a_j+b_j$,
linear discontinuous Galerkin transport gives

$$
a_j'=F_{j-1}-F_j,\qquad b_j'=6a_j-3(F_{j-1}+F_j),\qquad F_j=a_j+b_j.
$$

Primes denote derivatives in $\tau$. Take the same alternating
average of the $b_j$ to obtain $B$. Then $A'=-2(A+B)$ and $B'=6A$.
The sine starts at $(A,B)=(0,12/\pi^2)$.

**Keep** advances both numbers. **Rebuild** takes the same first
step, then resets $b_j$ to $(a_{j+1}-a_{j-1})/4$ after every
step. This sets $B$ to zero. Use 0.05 s steps, no limiter, and
solve the two equations exactly between resets. Starting at
$(a,b)$, the reading after a time $s$ in row crossings is

$$
K_s(a,b)=e^{-s}\left[a\cos(\sqrt{11}s)
-\frac{a+2b}{\sqrt{11}}\sin(\sqrt{11}s)\right].
$$

| Predicted $A$ | 2.50 s | 7.50 s |
| --- | ---: | ---: |
| Exact translation | −0.636620 | +0.636620 |
| Keep | −0.442999 | +0.157990 |
| Rebuild | −0.008770 | −0.001117 |

For Rebuild at tick $n$ use $K_{0.01}(a,b)K_{0.01}(1,0)^{n-1}$.
A smaller time step shortens the life of the first slope.

**Change the flux alone.** Let $l=a_j+b_j$ and $r=a_{j+1}-b_{j+1}$.
Set $F_j=(l+r+d(l-r))/2$. At $d=1$ we recover the departing
water's value. At $d=5$ the jump term acts five times as strongly.
Now $A'=-2(dA+B)$ and $B'=6A$. Even Keep gives −0.163360 and
−0.041639. It still carries a slope and gets the second sign wrong.
Try both values of $d$ with both rules.

**Spend the same two numbers on two narrower rows.** Give each
half-row its exact initial mean. Reconstruct a central slope from
the neighbouring means at all times, including release, and take
$d=1$. In continuous time the sine's alternating reading on the
original eight rows is $-(2/\pi)e^{-\tau}\sin(3\tau)$. The two
values are −0.385162 and +0.138857. This is close enough to Keep
to warrant timing both. The storage count here covers just the
transported horizontal velocity. A full water solver pays for
depth, other momenta, work arrays and possibly more steps.

## Hide the difference from both rules

Now give only row zero a sideways velocity. Divide it into nine
equal strips, counting from the downstream edge back upstream.
In each strip $u_0/U$ is a signed copy of one positive smooth
symmetric bump of integral one on its own unit interval, flat
and zero at both ends.

| Preparation | Signs in crossing order | First two | Next two and a half | Last four and a half |
| --- | --- | ---: | ---: | ---: |
| P | + + − + + + − + + | 2 | ½ | 2½ |
| Q | + − + + + + + − + | 0 | 2½ | 2½ |
| R | + + + − + − + + + | 2 | ½ | 2½ |

The totals count signed bump areas. Each sequence sums to five and
reads the same backwards. All three start at $A=5/72$, $B=0$,
with identical row means, slopes and pointwise kinetic energy.
Neither slope rule can distinguish them. Even the exact reading
agrees after half a crossing, when equal amounts occupy two
rows of opposite parity. Reserve R until after choosing what
to keep from P and Q.

For $0\le\tau\le1$ let $C$ be the signed area already across the
downstream face in those same units. Then $A=(5-2C)/72$. After
another whole crossing the sign reverses.

| Exact $72A$ | Release | $10/9$ s | $5/3$ s | 2.50 s | 7.50 s |
| --- | ---: | ---: | ---: | ---: | ---: |
| P | 5 | 1 | 3 | 0 | 0 |
| Q | 5 | 5 | 3 | 0 | 0 |
| R | 5 | 1 | −1 | 0 | 0 |

At $10/9$ s a single prediction from identical states for P and Q
must miss at least one reading by $2/72$ or more. That limit follows
from the initialization alone. An interval containing both readings
remains possible.

## What would a record of crossings buy?

For each original row $j$ let $L_j(r)$ be the integral of $u_0/U$
over its leading fraction $r$, with lengths in cells. Write
$M_j=L_j(1)$. At $\tau=k+r$ with $k$ whole crossings,

$$
a_j=M_{j-k}-L_{j-k}(r)+L_{j-k-1}(r)
$$

with indices modulo eight. The same amount leaves one row and
enters the next. This is a first-exit record for the original
water. Constant translation tells us how to use it again on
every later crossing.

After seeing P and Q, Opus proposed keeping three totals per row
with cuts at $2/9$ and $1/2$. Track the common displacement $Vt$
alongside them. At either fractional displacement every row
boundary falls between parcels. The totals give exact row means
at $10/9$, 2.50 and 7.50 s. A face between cuts may divide a
parcel whose internal profile is gone.

Now compare **P and R** at $5/3$ s. Their three totals agree.
The exact readings have opposite signs. Three **equal** thirds
separate this pair, but P and Q have identical third totals
$(1,3,1)$. Which three numbers earn their place depends on the
questions asked of them.

Both fractional deadlines fall between ticks of the 0.05 s stripe
clock. Read the translating solution at the stated times. To check
the original clock as well, let $F$ be the integral of the unit
bump up to its argument.
At tick 33 the two values of $72A$ for P and R are
$1+2F(0.97)$ and $1-2F(0.97)$. Since $F(0.97)>1/2$, the sign
test still works. A half-strip count gives the exact readings in
the table. For the magnitude at tick 33 we need more of the bump.

## Does seeing every stripe suffice?

Keep the [ordinary tangent donor](torque.ml) on the periodic rows.
Both halves move together. The depth and normal velocity are
constant, so each face transports the upstream velocity on that
same water. The experiment uses the player's arithmetic with a
periodic seam and no damping. At 180 Hz the two fractional
deadlines land on ticks 200 and 300. Always read back on the
original eight rows.

| Cells per row | P at $10/9$ s | Q at $10/9$ s | P at $5/3$ s | R at $5/3$ s |
| ---: | ---: | ---: | ---: | ---: |
| Translation | +0.013889 | +0.069444 | +0.041667 | −0.013889 |
| 1 | +0.044504 | +0.044504 | +0.035628 | +0.035628 |
| 3 | +0.043255 | +0.043255 | +0.028460 | +0.018898 |
| 9 | +0.032092 | +0.047023 | +0.020111 | +0.010390 |
| 27 | +0.028354 | +0.053546 | +0.023767 | +0.003174 |
| 81 | +0.022094 | +0.061160 | +0.030871 | −0.003300 |

One and three cells cannot distinguish P from Q at preparation.
Nine cells locate every signed strip, yet the update predicts the
wrong direction for R. Even 27 cells miss the sign. The signs at
27 and 81 persist at 360 and 720 Hz. To integrate part of a strip
these tests use $F(t)=1/(1+\exp(1/t-1/(1-t)))$ for $0<t<1$.
The exact table of half-strip counts requires only symmetry and
the unit area.

**Move only the reading time.** Keep R, 81 cells per row and 180 Hz.
At tick 300 ($5/3$ s) both readings are negative. At tick 255
($17/12$ s) translation gives $A=-0.002768$ and the donor gives
$+0.000954$. Translation reaches zero at ticks 250 and 350 and
is negative on ticks 251–349. The donor first goes negative at
tick 261 and stays negative through tick 355.

The [tests](stripe_test.ml) move all eighteen half-strips through
two circuits independently. Between the cuts of a compressed record
the reading is unavailable. The [finite observer](instrument.mli)
returns a table or two conflicting preparations for each question.
For the slope experiment compare a fourth-order Runge–Kutta step
on the rows with the alternating solution above, at 20 and 40 Hz.
Run the [emitter check](TURN.md#repeat-the-checks) to compare the
committed arithmetic to Lean.

This test separates information needed for a scheduled reading
from information needed to supply a flux at every step. A first-exit
record alone gives no law for a changing pressure gradient, a
turning trajectory or an unknown supply of incoming water.
