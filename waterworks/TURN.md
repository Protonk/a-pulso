# Angular momentum at a mirror

[Try the riddle](RIDDLE.md) before reading the calculation. It asks what
information a water solver needs at the next step. A cell can gain or
lose angular momentum in two ways. Its mean momentum changes, and the
water within it can redistribute momentum about the cell centre.

## Which way does a drop move?

Run the four-cell experiment from the repository root. It needs OCaml
and Dune alone.

```sh
cd waterworks
dune exec ./mirror.exe
dune exec ./torque_test.exe
```

Take the dimensionless square $[0,2]^2$ in unit cells. At one instant
the depth is uniformly one. Consider only the inviscid transport and
pressure terms. A uniform pressure gives zero net wall torque. These
are two smooth initial conditions for a depth model. They need not
remain level or have zero horizontal divergence.

For $s=+1$ or $-1$ set

$$
\begin{aligned}
u_s(x,y)&=s\big(\sin(2\pi x)-2\sin(4\pi x)\big)
             \big(1-3\cos^2(\pi y/2)\big),\\
v(x,y)&=2\cos(\pi x/2)\sin(\pi y/2).
\end{aligned}
$$

* The horizontal velocity vanishes everywhere on the vertical faces
  and at every cell centre. The vertical velocity is unchanged. Both
  fields obey the outer mirrors. A given passive concentration thus
  has the same instantaneous advective flux across every face.
* In each column the two sine terms cancel in the first $x$ moment.
  Each term has zero mean on every unit interval. This gives identical
  cell momenta and first moments about any origin, including the
  angular momentum about each cell centre.
* The squares agree pointwise. The factor depending on $y$ makes
  the cell mean of $u_s v$ zero in both rows. So even a measurement
  of the entire cell-averaged momentum flux tensor agrees.

Now measure the product **along the cut** $y=1$. There the row
factor is one. The total transverse flux is

$$
\int_0^2 u_s(x,1)v(x,1)\,dx=s\,\frac{32}{315\pi}.
$$

The product vanishes along $x=1$. With coordinates increasing right
and down, a positive $x$ momentum transfer to the next row decreases
the moment $x p_y-y p_x$ measured at cell centres. The lost moment
is accounted for by the lever arms from centres to faces.

Mark a disk of radius $1/16$ centred at $(3/8,7/8)$. Its entire
support lies in $1/4<x<1/2$, $2/3<y<1$. The first sine is positive,
the second negative and the row factor positive. Thus **every
point** moves horizontally with sign $s$ at release. The sign also
holds for the mean velocity under *any* unit mass distribution
supported there. The [OCaml reading](mirror.ml) estimates the
uniform disk mean at two sample resolutions.

| Preparation | Rate at cell centres | Face offset rate | Mean horizontal disk speed |
| --- | ---: | ---: | ---: |
| A | −0.032336242 | +0.032336242 | +2.235567 |
| B | +0.032336242 | −0.032336242 | −2.235567 |

The cell bottle sees one unit in the first cell in both cases, with
zero instantaneous mass transfer from that disk. A separate sensor
of its motion distinguishes this pair. It receives information from
the analytic field that a coarse water state has already discarded.
These are initial readings. No trajectory or later separation time
was assumed.

[Water.Unseen](../examples/Water/Unseen.lean) proves the moment,
stress, flux and dose results. The proof of the dose sign concerns
the averaged velocity. Interpreting it as the initial velocity of
a marked centroid assumes passive material transport.

## Why a corner is tempting

On a grid of square cells of width $d$, let $X$ denote the signed
flux of $y$ momentum across each internal vertical face, and $Y$
the flux of $x$ momentum across each horizontal one, per unit width.
The rate at cell centres from these transfers is
$d^2(\sum X-\sum Y)$. Each face acts once on each neighbour.
External normal forces have their own moments.

If each face averages two neighbouring samples of the same cross
stress, the interior cancels. Half of the top and bottom sums
minus half of the left and right sums remain, times $d^2$.
[Water.Torque](../examples/Water/Torque.lean) proves this identity for
any rectangular array of square cells. Another rule averages the
four neighbouring values at each interior vertex, sets wall vertices
to zero, then averages the endpoints of each face. Every interior
vertex enters each directional sum exactly once. Its net contribution
to the cell-centre moment is zero.

[CornerPool](joint.js) applies this rule only to the **within-half
covariance** in the fitted stress. It preserves the interior force
for quadratic stress and reproduces the first acceleration in the
[rotated strain](DEFORMATION.md#where-does-the-second-angle-effect-come-from).
It can also erase an entire field of alternating rows. Keep
the donor motion of momentum with water separate.

There is a second exact accounting for arbitrary internal face
fluxes. For a cell with transverse face values $l,r,t,b$ add
$d^2(t+b-l-r)/2$ to its rate about the cell centre. Each transfer
now acts at its face, and the combined moment balances. This is
`Torque.with_offsets`. It locates the impulse already supplied.
It cannot determine the next one. In particular both smooth
preparations above start with identical moments.

## Why applying that rule to everything fails

Use four unit cells again. Both rows have velocity $(-1,-1)$
at left and $(1,1)$ at right, equal in the two halves. The
[ordinary water flux](../examples/Water/Remap.lean) between columns
is zero. Between rows it is $-1$ at left and $+1$ at right.
If each transfer carries any tangential velocity between its two
neighbours, the four transverse fluxes are forced to be
$(X_0,X_1,Y_0,Y_1)=(0,0,1,1)$. The internal rate at cell centres is
$-2$. A prescribed zero would already contradict this water rule.

Even allowing arbitrary stresses encounters a problem. Test each
pair alone for a duration $0<t<1$. Require its tangential kinetic
energy to stay constant or decrease. On a moving face, choosing
stress $Y$ changes the energy by $t^2(Y-1)^2/(1-t^2)$, forcing
$Y=1$. On a still face the change is $2tX+(tX)^2$, forcing $X\le0$.
These four tests imply a rate of at most $-2$. This obstruction
does **not** imply that a coupled water step gains total energy.

## What happens at the actual pool wall?

From the repository root run

```sh
deno run waterworks/compare.js wall
deno run waterworks/compare.js adjustment
node waterworks/refine.js 3 wall
node waterworks/refine.js 5 adjustment
deno run waterworks/compare.js hoop
deno run waterworks/contact_clock.js
deno run waterworks/endurance.js
```

The [first-step check](wall.js) measures a sealed pool before damping.
Separate pressure, fitted normal stress and numerical reflection at
the mirror from the transverse donor flux and its covariance correction.
Each grid takes one step of duration $1/(480\,\mathrm{scale})$ seconds.
The numbers below are torque rates per unit density in m⁵/s².

| Smooth slip | Reflection | Donor | Fitted covariance | Shared covariance |
| --- | ---: | ---: | ---: | ---: |
| 192 × 96 | −0.215111 | −0.015763 | +0.00008776 | 0 |
| 576 × 288 | −0.071501 | −0.005397 | +0.00000975 | 0 |
| 960 × 480 | −0.042876 | −0.003256 | +0.00000351 | 0 |

With zero normal velocity in both halves, the fitted strip term
drops roughly as $d^2$, while the larger donor and reflection terms
drop roughly as $d$. The zero in the last column is exact in the
discrete identity. Floating-point runs match it to roundoff.
In the pressure control a bilinear squared depth leaves real
external torque, even with zero initial velocity. The ordinary
grid gives −9.691, the finest −9.786.

Now give just the **mean** zero normal velocity. Start the halves
with opposing normal velocities of magnitude 0.35 m/s at the wall.
The fitted strip term scales roughly as $d$. The reflected shear
response at the first cell is larger on finer grids. Follow the
[same preparation](adjustment.js) through 1/12 s to distinguish a
sharp start from persistent growth. The entries below are rates
of change of shear momentum in m²/s² during transport and exchange
in the fitted trial. The last column stays 5/192 m from the wall.

| Grid | First step, edge | Last step, edge | Last step, fixed location |
| --- | ---: | ---: | ---: |
| 192 × 96 | −25.39 | −0.360 | −0.360 |
| 576 × 288 | −76.19 | −0.195 | −0.554 |
| 960 × 480 | −126.98 | −0.146 | −0.677 |

The large initial response recedes at the edge. The fixed point still
changes under refinement. At 1/12 s on the ordinary grid, the fitted
covariance has supplied −0.000266 m⁵/s of angular impulse per unit
density, but pressure has supplied +0.012766 and the total change is
+0.011647. Forcing the total change to zero would discard the wall
reaction. The integrated balances close within $4\times10^{-13}$
m⁵/s across the tested grids, two preparations and three water rules.

In the [hoop experiment](DEFORMATION.md#can-the-hoop-fold-a-line)
the corner trial still gives three crossings with contact and one
without. The attached line measures 2.023 m instead of 2.022 m
with the original fitted rule. The corner and fitted trials spill 1926.91
and 1927.45 mL respectively at 120 Hz, differing by 0.54 mL. Halving the water
step changes the outcome by more than that. All twelve repeated
four-second trials passed the existing depth, work and volume
checks. These comparisons leave the choice of rule open.

## Repeat the checks

```sh
lake build Water Freeboard
lake env lean -DwarningAsError=true --run examples/EmitWater.lean
deno test --cached-only waterworks
(cd waterworks && dune build @all && dune runtest --force)
```

The [emitter](../examples/EmitWater.lean) checks the committed
[OCaml arithmetic](torque.ml) and [JavaScript formulas](torque.js)
against the definitions used in Lean. To regenerate after changing
a definition, rebuild and append `--write` to the emitter command.
The OCaml build itself requires no proof assistant.
[Independent checks](torque_test.ml) use signed grids, small exact
fractions, a separate energy expansion and numerical quadrature.
The proofs cover real arithmetic. The printer, floating point, grid
solver and interpretation of the physical experiment remain separate
checks.
