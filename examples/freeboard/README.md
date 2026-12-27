# Freeboard

[Freeboard](https://protonk.github.io/a-pulso/freeboard/) is an experiment
with a returning wave. The surface and the water below it can carry
different currents. The solver advances both, even after the last touch.

To play locally, run `python3 -m http.server --directory site` from the
repository root and open [the pool](http://localhost:8000/freeboard/) in
a browser with WebGL 2. The [page](../../site/freeboard/) uses the same
[Lean-generated module](../../site/motion.js) as [Two threads](../Water/README.md).

## Catch the reflection

Run `node examples/freeboard/check.mjs` with Node 22.7 or later. The script uses the browser's solver
and surface sampler. It sweeps 18 delays. At the midpoint of the long axis,
push from y = 4 to y = 1 in 0.32 s. Reverse that path at the indicated time
from the **start** of the first push. Each stroke alone stays inside.

| Delay (s) | Peak above rest through 3.5 s (cm) | Escaped by 3.5 s (L) |
| ---: | ---: | ---: |
| 0.75 | 32.8 | 0 |
| 0.85 | 32.8 | 0 |
| 1.25 | 41.8 | 5.673 |
| 1.35 | 43.6 | 7.591 |
| 1.45 | 42.2 | 5.059 |
| 1.75 | 32.8 | 0 |

At 1.35 s the second push follows the returning crest. Water crosses
the near wall while the rest of the wave reflects. By 10 s all 7.591 L
have landed. The 0.75 s and 1.75 s runs stay dry outside through 10 s.
The litre counts describe this discretization at this resolution.

The checks also cover equilibrium, four reflected pulses, an oblique corner
impact with and without overflow, all 576 boundary samples, input resampling,
30–144 Hz playback, held reversals and sustained circles. We run 220 rapid
strokes both with normal limits and with full strength artificially restored
every 150 ms to stress the solver. The initial inventory is 56 m³.
The tests allow an absolute discrepancy of 10⁻⁹ m³. The largest measured
discrepancy was below 4 × 10⁻¹² m³.

Run `node examples/freeboard/contact.mjs` to exercise the projection,
entry and exit, two concurrent contacts, held flicks, and replay of samples
delivered at frame boundaries. This second check uses the moving mesh,
including a crest above the resting hit plane, at desktop and phone sizes.

## What would a depth average miss?

Run `node examples/freeboard/layers.mjs`. The experiment replays the
1.35 s pair twice. At 1.675 s both strokes have finished and no water has
escaped. In the second pool it interchanges the upper and lower currents
in every cell. This edit preserves surface height, total horizontal
momentum and kinetic energy cell by cell. There is no further push.

| Currents at 1.675 s | Escaped by 3.5 s (L) |
| --- | ---: |
| Kept | 7.591 |
| Interchanged | 6.745 |

The surface and bed have different boundary conditions. In the
[fixed-depth step](../Water/README.md) the mean after any positive
interval depends on which current was on top. Lean proves this for the
isolated step. The spill comparison is a numerical experiment with the
whole pool. Interchanging layers is an edit to the model state, outside
the ordinary hand controls.

## What moves

- **Pool.** [fluid.js](../../site/freeboard/fluid.js) keeps depth, total
  horizontal momentum and the difference in momentum between the two
  halves of each column. The grid has 192 × 96 cells in a 10 × 5 m basin.
  Each half transports momentum with its own velocity under a shared
  hydrostatic head. Opposing currents can transport momentum even at
  zero mean velocity. After a sweep, the thicker layer transfers its
  surplus with its own velocity, restoring equal thickness. This follows
  the layer exchange idea of [Audusse, Bristeau, Perthame and Sainte-Marie](https://numdam.org/item/10.1051/m2an/2010036.pdf).
  Here the normal flux uses Rusanov dissipation and each mass flux carries
  the upwind tangential velocity. Sweep order alternates. Ticks last
  1/120 s with shorter substeps for the directional Courant limit of 0.76.
- **Vertical mixing.** With depth fixed, the two layer averages select a
  first and third cosine. Each [unforced step](../Water/Column.lean)
  damps both modes, with zero velocity at the bed and zero shear at the
  surface. The effective viscosity sets the slow mode’s rate to 0.09 per
  second at the resting depth of 1.12 m, retaining the former pool’s decay
  scale. This is a model parameter. Horizontal smoothing comes from
  the numerical fluxes.
- **Hand.** Intersect the last drawn triangles with a viewing ray, accounting
  for the near walls. Track each contact on a horizontal plane through the
  hit until it leaves the water or pauses. This keeps a passing crest from
  moving a parked finger. Buffer one solver tick (8.3 ms). Sample a
  stroke at tick boundaries and integrate velocity relaxation along each
  chord under a smooth elliptical footprint. The push follows the first
  cosine in depth, so its upper increment is larger. The work calculation
  charges both layers. Slow motions and the tail
  of a long push have a narrower reach. A straight sweep from rest has
  at most 6.5 absolute impulse and 3.3 positive work per unit density.
  The shared reserve recovers after 75 ms of rest, or progressively as
  the path turns away from its recent heading. Lifting gives no extra
  strength. In T seconds even repeated reversals can use at most
  6.5 + 12T impulse and 3.3 × (1 + 12T/6.5) positive work. A stationary
  finger injects no energy.
- **Wall.** Mirror the normal momentum, then remove only the discharge over
  the 1.46 m crest. For excess depth H > 0, critical depth is 2H/3 and
  outgoing speed is √(2gH/3). Their product gives volume flux per metre.
  Outflow leaves the top layer with this normal speed and its own
  tangential velocity. Water from the lower half replaces half the lost
  depth. Both faces at a corner share the same head and available volume.
  This follows the separation between [reflection](https://anuga.readthedocs.io/en/latest/setup_anuga_script/boundaries.html)
  and [weir discharge](https://anuga.readthedocs.io/en/develop/setup_anuga_script/riverwalls.html)
  in ANUGA, simplified to a permanently free outfall.
- **Runoff.** [runoff.js](../../site/freeboard/runoff.js) collects each
  face’s discharge over one tick. The coping drops 1.6 cm in 34 cm. Gravity
  accelerates the packet across this slope before horizontal launch and
  ballistic flight. Landing transfers volume and
  horizontal momentum to a 10 cm donor-cell grid with gravity, friction
  and a pinned film. Its closed outer boundary is about 4 m from the pool.
  Reset is the only refill.
- **Picture.** The irregular 48 × 24 mesh samples depth bilinearly.
  Extra triangles at the walls sample every boundary cell. Contacts use
  the drawn surface. Triangle normals drive highlights and distort a first
  pass of the tiles and ladder. Small glints follow the upper layer’s
  velocity sampled at the vertices. Two short, overlapping traces estimate
  their drift without storing particles or feeding back into the water.
  The extra glints and the thickness of
  the drawn ribbons are stylized. They contribute no water or momentum.

This hydrostatic approximation smooths short waves. It omits vertical
acceleration, overturning, submerged weirs and feedback from puddles. It
has no calibration against a real pool. The pool has a free surface and
walls, outside the scope of the periodic lifetime theorems.

## Developer controls

Append `?dev` to the page URL. In the console, `freeboard.inspect(x,y)`
reports depth, mean velocity, the two layer velocities (`upper`, `lower`),
local energy, pool energy relative to rest, shear energy,
peak height, flux, inventory, tick and frame timing, impulse and work.
Coordinates are metres from the far corner. Energy and work use unit density.
`freeboard.pool.boundary` holds m³/s by face, ordered far, right, near,
left. Compare `?dev&mesh=alternate` and `?dev&mesh=grid` for coarser meshes.

After dragging, save `const path = freeboard.record` before Reset.
`freeboard.replay(path)` runs it again from rest. An optional second argument
advances to a time in seconds and pauses. Each event contains its arrival
tick, simulation time, x, y, a flag for a new path segment and an optional
contact slot (0 or 1). Both contacts share one reserve. The fields `impulse`
and `supplied` report used capacity, while `totalImpulse` and `totalSupplied`
accumulate absolute impulse and positive work since Reset.

```js
const pair = [[0, 0, 5, 4, true], [0, .32, 5, 1, false],
              [0, 1.35, 5, 1, true], [0, 1.67, 5, 4, false]]
freeboard.replay(pair, 2.05)
freeboard.inspect(5, 5)
freeboard.advance(.82)
freeboard.pause(false)
```
