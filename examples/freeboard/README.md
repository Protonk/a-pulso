# Freeboard

From the repository root run `python3 -m http.server --directory site` and open
[Freeboard](http://localhost:8000/freeboard/). The static directory
[`site/freeboard`](../../site/freeboard/) contains the whole toy. It needs
WebGL 2 and ES modules. It runs its own free-surface model, separate from
A Pulso's periodic Navier–Stokes development.

## Catch the reflection

Run `node examples/freeboard/check.mjs` with Node 22.7 or later, or
`deno run examples/freeboard/check.mjs`. The script uses the browser's solver
and surface sampler. It sweeps 18 delays. At the midpoint of the long axis,
push from y = 4 to y = 1 in 0.32 s. Reverse that path at the indicated time
from the **start** of the first push. Each stroke alone stays inside.

| Delay (s) | Peak above rest through 3.5 s (cm) | Escaped by 3.5 s (L) |
| ---: | ---: | ---: |
| 0.75 | 32.3 | 0 |
| 0.85 | 32.3 | 0 |
| 1.25 | 42.3 | 6.760 |
| 1.35 | 44.3 | 9.118 |
| 1.45 | 43.0 | 6.307 |
| 1.75 | 32.3 | 0 |

At 1.35 s the second push follows the returning crest. Some water crosses
the near wall and a wave returns from it. Later reflections bring the total
to 9.231 L by 10 s. The 0.75 s and 1.75 s runs remain dry outside at 10 s.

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

## What moves

- **Pool.** [fluid.js](../../site/freeboard/fluid.js) advances depth and
  two horizontal momenta on a flat 192 × 96 grid in a 10 × 5 m basin.
  Directionally split first-order Rusanov fluxes transport depth and normal
  momentum. The mass flux carries upwind tangential velocity. Sweep order
  alternates. Ticks last 1/120 s with shorter substeps at a directional
  Courant limit of 0.76. Linear drag acts at 0.09 per second.
- **Hand.** Intersect the last drawn triangles with a viewing ray, accounting
  for the near walls. Track each contact on a horizontal plane through the
  hit until it leaves the water or pauses. This keeps a passing crest from
  moving a parked finger. Buffer one solver tick (8.3 ms). Sample a
  stroke at tick boundaries and integrate velocity relaxation along each
  chord under a smooth elliptical footprint. Slow motions and the tail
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
  Outflow carries this normal speed and the local tangential velocity.
  Both faces at a corner share the same head and available volume.
  This follows the separation between [reflection](https://anuga.readthedocs.io/en/latest/setup_anuga_script/boundaries.html)
  and [weir discharge](https://anuga.readthedocs.io/en/develop/setup_anuga_script/riverwalls.html)
  in ANUGA, simplified to a permanently free outfall.
- **Runoff.** [runoff.js](../../site/freeboard/runoff.js) groups each face's
  discharge over 25 ms, follows it across 34 cm of coping with a small
  outward acceleration, then tracks ballistic flight. Edge losses and
  partial rebounds approximate breakup. Landing transfers volume and
  horizontal momentum to a 10 cm donor-cell grid with gravity, friction
  and a pinned film. Its closed outer boundary is about 4 m from the pool.
  Reset is the only refill.
- **Picture.** The irregular 48 × 24 mesh samples depth bilinearly.
  Extra triangles at the walls sample every boundary cell. A small optical
  ripple vanishes at the rim. Triangle normals drive highlights and distort
  a first pass of the tiles and ladder. Small glints follow the horizontal
  velocity sampled at the vertices. Two short, overlapping traces estimate
  their drift without storing particles or feeding back into the water.
  The ribbons and extra glints on
  droplets visualize the tracked water. Their drawn thickness is stylized.

The approximation smooths short waves and omits vertical circulation,
breaking-wave overturning, submerged weirs and feedback from puddles.
The tests check behavior and inventory, without calibrating against a real pool.

## Developer controls

Append `?dev` to the page URL. In the console, `freeboard.inspect(x,y)`
reports local depth, velocity and energy, pool energy relative to rest,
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
