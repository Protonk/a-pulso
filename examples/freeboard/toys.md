# Freeboard toys

Open [Freeboard with toys enabled](https://protonk.github.io/a-pulso/freeboard/?toys)
or serve `site` locally and visit `/freeboard/?toys`. The console is the
interface. The ordinary page loads no toys. `?dev` also works. Older
links with `?experiment` and the name `freeboard.experiment` remain valid.

~~~js
const toys = freeboard.toys
const h = toys.hoop()
~~~

Try **L** to lock the axle, **F** to let it turn freely, **P** to power
it and **R** to reverse the drive. The keys work on the page. Use the
mouse, touch or arrow keys to interfere with the water. The red bead
marks one place on the hoop. The pink specks follow the surface current.

~~~js
h.read()
h.lock()
h.free()
h.reverse()
h.power(Math.PI / 3)
h.close()
~~~

## Visit the wave out of order

Use `toys.sealedStrip().at(1.63)` for the uninterrupted linear
wave or `toys.stripRun()` to add dated first-mode impulses. These
private runs share the equations of [the visible strip](https://protonk.github.io/a-pulso/freeboard/?strip).
[Try the signed push and the first encounter with a rim](sealed.md).

For [one open end](wall.md), try `const wall = toys.openStrip();`.
This run uses sample numbers. Compare `wall.at(190)` with
`wall.station(5)(190)` for the same outlet at 19/24 s. At sample
916 the release has stopped. Look at `returnDrop`.

To try the immediate drop at the varying depth of each wet face,
use `new toys.OutletPool()` alongside `new toys.Pool()`.
Both take hand strokes and couple to a moving hoop.
[Repeat the same corner throw](outlet.md) and compare the litres.

## Two parcels over the same edge

At the right wall, send out two litres twice. Reverse the velocity
along the wall between departures. Give both departures the same date.

~~~js
const parcel = {time: 0.037, side: 1, along: 2.526, volume: 0.002, normal: 0.36}
const pair = [0.42, -0.42].map(tangent => toys.release({...parcel, tangent}))
const date = pair[0].arrival
pair.map(p => toys.flightAt(p, date).y)
toys.flightInventory(pair, date)
~~~

The tangential momenta sum to zero. The landings are about a metre
apart. The ordinary outlet averages departures on one face in one
tick and would send out a single packet. Both calculations use the
same slope, launch speed and ballistic flight.

Use metres, seconds, m³ and m/s. Sides 0–3 are far, right, near and
left, with distance measured from the low-coordinate end. A reading
before release is `null`. From landing onward the reading is the
receipt at impact. The inventory includes the horizontal impulse of
the coping. It stops accounting for momentum at delivery to the deck.
If the parcel reaches the end of its wall before it takes flight,
`leavesFace` gives that date and later readings flag `extrapolated`.
The ramp law continues straight through a corner in this model.
[Replay the checks](flight.mjs).

## Putting it down

There is one display. `toys.current` is its active handle or `null`.
`toys.close()`, the current handle's `close()`, Escape and the first
Reset put the toy away. A second close is harmless. A second Reset
refills the ordinary pool. A handle from an earlier toy cannot close or
step the next one.

- Opening a toy parks the player, including its tick, partial frame,
  recording, pending replay, marks, runoff and pause state. Closing
  redraws that same simulation. Time spent in a toy is never charged
  to the parked player. Switching ends pointer contact.
- A toy starts with a private copy of the parked water, hand samples
  already fed and, for a full world, water outside the pool. It gets
  fresh marks and a fresh recording. Future replay input stays parked.
  Opening another toy replaces the first. Pass `source: h.pool` to
  carry water from one toy into the next, or `source: new toys.Pool()`
  for still water. A bare Pool has no outside water.
- `freeboard.pool`, `freeboard.inspect()`, `freeboard.record`,
  `freeboard.marks` and `freeboard.paused` refer to the displayed run.
  The pool itself is mutable. `toys.fork()` gives an independent
  two-layer pool inside the rim. A recording contains hand events only.
- `toys.replay(events, seconds)` plays a recording from rest on a private
  run. Omit seconds for live playback. With no toy open the older
  `freeboard.replay` replaces the player. With a toy open it replaces
  only the toy.

## Catch the return

In [Freeboard with toys](https://protonk.github.io/a-pulso/freeboard/?toys),
`freeboard.toys.returnStroke(1.35)` plays two strokes from rest. The
hand travels three metres in 0.32 seconds, then retraces its path.
The delay is measured in seconds from the start of the first stroke.
Each call opens a fresh replay. Escape returns to the parked pool.

Pass a second argument to stop at a given time. This reads litres
over the rim after 3.5 seconds in each trial.

~~~js
[.75, 1.35, 1.75].map(delay => {
  const run = freeboard.toys.returnStroke(delay, 3.5)
  const litres = 1000 * run.pool.escaped
  run.close()
  return litres
})
~~~

## Which way will the water go?

Two taps eight cells to either side of a station leave it at rest for
three ticks. The arguments move the taps by whole rows towards the
near wall. The station stays at column 97, row 49.

~~~js
const pair = toys.twoTaps(0, 2)
const mirror = toys.twoTaps(2, 0)
console.table(pair.records)
Math.min(...pair.candidates.map(Math.abs))
console.table([pair.read(), mirror.read(), toys.twoTaps(0, 0).read()])
~~~

Each neighbouring record contains depth in metres and two unsigned
velocities along the pool's short side in m/s. The layer labels survive.
The side labels are gone. At tick four both placements and all sixteen
assignments of signs give 32 candidates for `momentum`, the depth times
the mean x velocity in m²/s after the first sweep. For the first two
runs the list misses zero. With both taps in line the list includes zero.

Each `read()` runs a fresh copy. It returns `momentum` in the x sweep,
then the surface x velocities `surface` and `next` in m/s at the ends of
ticks four and five. Supply an x velocity between −0.25 and 0.25 m/s
to replace the current in just the next row at column 97. Both layers
turn towards the station at a fixed speed of $\sqrt{1/8}$ m/s.

~~~js
console.table([0.25, -0.25, -0.16587825957].map(x => pair.read(x)))
const preview = toys.show(pair.snapshot(-0.25))
preview.close()
~~~

The transverse sweep can carry momentum from this cell into the
station before the surface reading. The last setting cancels the
reading to within $10^{-12}$ m/s for one tick. The preview shows
the edited pool before tick four. Neither reading nor taking a
snapshot replaces the live pool.

[The face calculation](../Water/Face.lean) gives the four possible
normal fluxes on each side. Run `node examples/freeboard/decision.mjs`
to put each assignment into the solver and find the cancellation.

## What crosses the face?

Two neighbours push into a resting column. The player (`profile`)
integrates the square of the fitted current in each half. Compare
it with a control (`slabs`) that squares each half's average.

~~~js
const stress = freeboard.toys.stress
const hit = stress()
hit.slabs[0]
hit.profile[0]
console.table(hit.halfway.runs.map(({ n, fixed, local }) => ({
  n, common: fixed.history[0].transport, local: local.history[0].transport
})))
stress.once()
stress.once('reflected')
console.table(stress.widths())
console.table(stress.turns())
stress.returnStroke(1.35)
~~~

`transport` measures the middle cell's momentum after transport and
`mixed` reads it after the viscous step. Both use m²/s. Compare
`hit.fitted`, `hit.halfway` and `hit.shifted` in the table. The
[collision notes](stress.md) explain how changing the numerical speed
can turn the middle reading around.

`once()` refits only the middle after one step. In the reflected
collision, the two incoming columns trade places and every velocity
reverses. Which of the changes survives the reflection?

`widths()` splits
each horizontal block into smaller cells and measures the original
middle block. `turns()` records first positive samples. Pass 2 or 4
to shorten the tick by that factor. `returnStroke(delay, divisor)`
uses the two gestures in the full pool with the same choices of tick
divisor. These synchronous experiments use private water and leave
the displayed pool alone.

## How long can a cell stay still beside a current?

In row 47 both layers of columns 64 through 127 start at 0.4 m/s
along x. All other water is still and level. There is no hand input.
Watch three cells one row over. Each call runs a fresh pool off screen
and leaves the displayed pool and any open toy alone.

~~~js
const run = freeboard.toys.arrival()
console.table(run.history.slice(-3))
console.table(freeboard.toys.arrival(11).history.slice(-3))
~~~

The distance `d` counts columns to the first still cell beyond either
end of the current. It ranges from 1 to 31 and defaults to 12.
In row 48, `left`, `right` and `middle` give the depth-mean y velocities
at columns `63 + d`, `128 - d` and 95. The x velocities at the left
station and its moving neighbour in row 47 are `leftX` and `neighbour`.
All velocities are in m/s. The history runs from launch to tick
`d + 1` at 120 ticks per second. `run.pool` holds the last state.

Each cell carries depth and the mean and contrast momenta along
both axes. Before either end reaches a column, the two layers carry
no water across rows there and the pressure terms balance. The
current mixes locally. Each x sweep can bring a change one column
closer from each end. At distance 12 both stations stay exactly at
rest through tick 11, then move in opposite y directions.

At distance 11 the left station changes depth and moves along x on
tick 11. Both layers still have zero y velocity. This tick sweeps y
first. In the x sweep, water crosses the outer face of each station
to the left in both layers. The left station sends its own water.
The right station receives its neighbour's transverse motion.

Run `node examples/freeboard/arrival.mjs` to check the shrinking
band of uniform columns through both sweeps, spill and mixing.
It also checks that each tick takes one accepted pair of sweeps.
[The one-face test](../Water/Arrival.lean) gives the condition for
both transverse momenta to stay zero through exchange and mixing.
The tick counts belong to this grid.

### Does the wait last as long on a faster clock?

Keep the grid, current and stations fixed at distance 12. Vary only
the length of a tick. This runs 900 ticks in four private pools
synchronously, so the browser may pause briefly.

~~~js
console.table(freeboard.toys.arrival.clocks())
~~~

At the left station the first nonzero y velocity (`firstY`, in m/s)
occurs on tick 12 in each run. Its time (`firstSeconds`) halves
with the tick length `dt`. Now wait for a speed of at least 1 mm/s
along y. `thresholdSeconds` records the first sample to reach it.
`finalY` gives the signed velocity in m/s at half a second.

| Ticks/s | First nonzero (s) | First speed ≥ 1 mm/s (s) | Final y (m/s) |
|---:|---:|---:|---:|
| 120 | 0.1000 | 0.150000 | −0.005909 |
| 240 | 0.0500 | 0.133333 | −0.005362 |
| 480 | 0.0250 | 0.129167 | −0.005205 |
| 960 | 0.0125 | 0.125000 | −0.005147 |

The first nonzero reading at 960 ticks/s is about −1.1 × 10⁻¹⁶ m/s.
Rounding can affect the first nonzero tick. The four trials give
no rule for that tick under further refinement.

## Do the currents run together?

This toy starts a fresh private pool per call, with two currents along
adjacent rows. It leaves the displayed pool and any mounted toy alone.
Two moving probes read only speeds. Neither is a particle.

~~~js
const cross = freeboard.toys.crossing;
const p = cross(), q = cross(0.19);
console.table([p.control, q.control]);
console.table([p.speeds, q.speeds]);
console.table([p, q].map((run) => ({
  predicted: cross.predict(run.speeds),
  measured: run.product,
})));
~~~

Each list contains seven speeds in m/s from 0 to 0.6 s inclusive,
0.1 s apart. The probes interpolate at column 95 between the centres
of rows 47 and 48. They start together on 47 and finish together
halfway across. `product` multiplies the signed surface velocities of
the two rows at the finish, in m²/s². Its sign tells us whether they
run together. Zero means at least one surface is still along this axis.

**Keep the dates and change the path.** At local column time $t$ let
$z=(1-e^{-8t})/(1-e^{-8T})$, where $T$ is the final local time. Over
this window the stations stay level and share one clock. Divide out
the slow decay. The two signed surface components become $a+bz$ and
$c+dz$. `cross(shift)` adds the shift to $b$ and subtracts it from $c$
before launch. It accepts 0 through 0.25 m/s.

The control reads with weights proportional to $1,z$. Its middle
coefficient $b+c$ stays fixed under this change, even in the signed
trace. The second probe uses $1,z^2$. Removing the decay and the
averaging denominator gives the absolute value of one cubic. Seven
values determine its square and therefore the cubic up to a common
sign. Both signs give the same product at $z=1$.

`cross.predict` expects the seven numbers from `speeds`, in order.
It interpolates cubics using alternate samples and tries both signs
at each of those dates after fixing the first. It checks all seven
normalised speeds to $10^{-11}$ and rejects absent fits or products
spanning more than $10^{-10}$. These are numerical tolerances for
these pool runs. Avoid inferring a direction from the sign of a
rounding residual at zero. Try shifts 0.18, 0.19 and 0.20.

[Water.Crossing](../Water/Crossing.lean) treats isolated columns over
the reals. Run `node examples/freeboard/crossing.mjs` to check both
columns against the solver, including the ticks between readings.
The control speeds agree to rounding in the two runs above. The final
products are about $-0.032315$ and $0.00008976$.

## Move a detector past two bends

This optical experiment borrows the display and parks the pool. An
ideal strip has two semicircular bends of radius `R`. Only the bends
receive light. The dotted straight run between them has length
`gap` in units of `R`. The left and right apertures are named in
order along the **unfolded** strip.

~~~js
const b = freeboard.toys.bends()
b.read()
b.gap(0)
b.at(0)
b.gap(2.4)
b.at(0.02)
b.close()
~~~

The orange line marks the detector. At `x = 0.02`, closing the gap
changes the bottom reading from 0.4393 to 15.2194. Both upper strips
stay fixed. What happens at the centre? The controls accept the full
gap from 0 to 8 and a detector position from −0.2 to 0.2. Each returns
the current reading. `b.scan()` gives all 401 displayed samples. Both
`read` and `scan` still work after closing.

At the halfway screen, moving the apertures apart multiplies their
fields by opposite phases. The individual intensities and their sum
(`incoherent`) lose those phases. The bottom strip adds the fields
before taking the squared magnitude (`coherent`). All three strips use
one fixed exposure. The detector evaluates the integral at its own
coordinate, including between display samples.

One off-centre reading can repeat. With `x = 0.02`, compare gaps
`0` and `2 * Math.PI`, then move to `0.01`. For a calculation without
borrowing the display, `toys.makeBends({ gap: 0, x: 0.01 })` has the
same four measurement and adjustment methods.

The [calculation](../../site/freeboard/bends.js) uses $\epsilon=0.02$.
Write $L$ for the full gap. For the left aperture it integrates

$$
 \frac{1}{\sqrt{2\pi\epsilon}}\int_0^\pi
 \exp\!\left(\frac{i}{\epsilon}
 [u^2/2+\cos u-1+x(u+L/2)]\right)\,du .
$$

The right aperture uses $-x$. These are numerical readings for a
prescribed plate. The pool's water and lighting play no part in them.
`node examples/freeboard/bends.mjs` checks the paired result by
integrating both apertures together.

## Get the water to turn the hoop

Start from rest. A paused run moves by the requested seconds rounded
to ticks at 120 Hz. `advance` is synchronous. For longer runs, use
`await wheel.advanceAsync(seconds)` to draw and accept input between
batches. It resolves to true on completion and false if interrupted
by closing, replacing, pausing, resuming or another advance. It uses
the page's animation frames, so keep the tab visible. For real-time
play call `wheel.pause(false)`.

~~~js
const wheel = toys.hoop({ paused: true, source: new toys.Pool() })
wheel.advance(6)
wheel.lock()
wheel.advance(.5)
console.table(wheel.sample())
console.table(wheel.sample(.5))
const red = wheel.sample()[0]
console.log([0, 1, 2].map(t => toys.coast(red, t).surface))
wheel.free()
wheel.read().omega
wheel.advance(.5)
wheel.read().omega
wheel.close()
~~~

The brake takes the rotor to zero instantly. At release the only way
it can start turning again is through the water. The answer depends
on how long the beads obstructed the current. With the half-second
stop above, the speed half a second after release is about 0.226 rad/s.

Each sample includes the depth `h`, mean `m` and half-difference `s`
of the two layer velocities, so it can go straight into `toys.coast`.
At the red bead, `red.contact` gives the velocity the drag rule
would use at the centre of its patch. With the brake still on,
it reads +0.150 m/s. The surface there runs the other way.
Compare `toys.coast(red, 0).a` with `red.contact`. In this fit
they always have the same sign. In Lean, [`Freeboard.saved` and
`Freeboard.coast`](../Water/README.md#start-from-the-red-bead)
use this same velocity pair in m/s. The latter takes seconds and
performs the clock conversion at the saved depth.

The three calls start from the same red bead sample. Holding the depth
fixed and letting just that profile mix gives surface velocities of
−0.282, −0.029 and +0.074 m/s. The hoop and pool stay paused during
this calculation. The next `wheel.advance` continues from the stopped
hoop with all eight beads in that same water.

For the [worn tile](scuff.mjs), `toys.station(17, 1, 'x').read(pool)`
saves the local `mixing` rate as well. `toys.coast` uses the saved rate
when present and ordinary glaze otherwise.

The two tables ask what happens at the beads and halfway between
them. `sample(offset)` measures the current along the positive
direction of rotation at each of these locations. Offset is in bead
spacings. After that half-second stop, averaging the eight samples
in each group gives the following velocities in m/s.

| Location | Mean | Upper | Lower | Reconstructed surface |
|---|---:|---:|---:|---:|
| Bead centres | +0.265 | +0.073 | +0.457 | −0.254 |
| Midpoints of the arcs | +0.646 | +0.775 | +0.517 | +0.707 |

The surface runs backwards at the stopped beads on average, even
with both layer averages pointing forwards. The drag samples a
patch of water at each bead. A single point on the surface does
not determine the torque.

To repeat a trial, save `const source = wheel.pool;` while paused.
Each new hoop copies `source`, so you can reuse it after replacing
the original toy. Save `const { angle } = wheel.read();` too and pass
`{ source, angle, mode: 'locked', paused: true }` to `toys.hoop` to
start at the same angle in radians. One tick takes `toys.DT` seconds.

### Two releases from rest

After one powered turn, save the water and the angle. Fit a fresh
locked hoop to each copy. Hold one for a quarter second and the other
for half a second. Which will turn faster after one free tick? Will
the order hold after half a second of free motion?

~~~js
{
  const drive = toys.hoop({ paused: true, source: new toys.Pool() });
  if (!await drive.advanceAsync(6)) {
    throw new Error('Drive interrupted');
  }
  const source = drive.pool;
  const { angle } = drive.read();
  const trials = [];
  for (const hold of [0.25, 0.5]) {
    const trial = toys.hoop({ source, angle, mode: 'locked', paused: true });
    if (!await trial.advanceAsync(hold)) {
      throw new Error('Hold interrupted');
    }
    trial.free();
    trial.advance(toys.DT);
    const firstTick = trial.read().omega;
    if (!await trial.advanceAsync(59 * toys.DT)) {
      throw new Error('Release interrupted');
    }
    trials.push({ hold, firstTick, halfSecond: trial.read().omega });
    trial.close();
  }
  console.table(trials);
}
~~~

Both hoops start their free motion at zero speed and the same angle.
The water has spent different times pushing against stationary beads.
The shorter hold gives about 0.034 versus 0.019 rad/s on the first
tick and 0.308 versus 0.226 rad/s after 60 ticks. Try another pair of
holds. Does the ordering persist?

### Reverse the motor

A more surprising trial starts with ten forward laps. Give the motor
half a second in reverse, brake to rest, then release immediately.

~~~js
const back = toys.hoop({ paused: true, source: new toys.Pool() })
await back.advanceAsync(60)
back.reverse()
back.advance(.5)
back.lock()
back.free()
back.advance(.5)
back.read().omega
back.advance(.5)
back.read().omega
back.advance(1)
back.read().omega
back.close()
~~~

At half a second it turns backwards at −0.04685 rad/s. At one second
it turns forwards at +0.00428 rad/s and at two seconds it reaches
+0.04747 rad/s. The first positive tick in this run is 103 after release. These are numerical observations on this grid.

Run `node examples/freeboard/hoop.mjs --laps` for the whole series.
The default drive makes a turn in six seconds. The mean torque per unit
density drops from 6.634 on the first turn to 5.104 on the tenth. Most
of the drop happens by the second turn. After ten laps the following
speeds are measured half a second after release.

| Previous restraint | Angular speed (rad/s) |
|---|---:|
| Let go at full speed | 0.655 |
| Stop, release immediately | 0.527 |
| Hold 0.5 s | 0.231 |
| Hold 1 s | 0.158 |
| Hold 4 s | 0.036 |
| Hold 8 s | 0.011 |

### Controls and units

Both `toys.hoop(options)` and the headless `makeHoop(options)` accept
the following parameters. Coordinates are metres from the far corner.

| Option | Default | Meaning |
|---|---:|---|
| `x`, `y` | 5, 2.5 | Fixed axle |
| `radius` | 1.75 | Distance from axle to each bead |
| `beads` | 8 | Equally spaced. Try four at x = 3 |
| `width` | 0.24 | Radius of each permeable drag patch. Patches must fit and be disjoint |
| `speed` | π/3 | Signed drive speed in rad/s, magnitude at most 2 |
| `angle` | 0 | Initial direction of the red bead in radians from +x towards +y |
| `mode` | `'powered'` | Also `'locked'` or `'free'`, both initially at rest |
| `inertia` | 1.6 | Rotor moment of inertia per unit density |
| `drag` | 18 | Rate per second at a bead centre |

The browser adds `source`, `paused` (default false) and `specks`
(default 140). `h.centres()` and `h.specks()` return positions.
`h.read()` gives the current `mode`, actual `omega`, drive setting
`speed`, signed `turns`, `angle` and elapsed `ticks`. The signed
torque delivered **to the water** over the last tick is `load`. In
free motion the rotor receives the opposite torque. In powered or
locked motion the axle supplies `shaft` to maintain speed. A lock
can exert torque at zero power. Switching modes clears the last-tick
readings. `kinetic` is rotor energy. `switchWork` counts instantaneous
changes to it, `shaftWork` integrates shaft power between switches
and `waterWork` accumulates the energy change at bead contact. All
are per unit density. The hand's separate reserve pays for hand gestures.

[hoop.js](../../site/freeboard/hoop.js) samples the moving patches at a
predicted half step. Each cell relaxes towards rigid rotation through the
same two-layer velocity and work formulas as the hand. The free rotor and
all these cells share one solve for the final angular speed. The test
checks angular momentum and work across that exchange alone. Walls,
bed and subsequent transport also affect the water. The beads displace
no volume. This is a toy for exploring drag, with no swimmer calibration.

## Use or extend another toy

The [module](../../site/freeboard/toys.js) also exports the
[station](station.md), [touch](touch.md), [paired and spill](control.md)
and [fifth mode](README.md#does-the-hidden-current-come-back) tools.
Calculation calls such as `toys.trial()` and `toys.fifth()` need no
display. `toys.show(pool)` displays a private static copy. Compare
several snapshots, then use `toys.close()`. A snapshot refuses to
advance, including via `freeboard.advance`. The older
`freeboard.pause(false)` also exits a snapshot and starts the player.

For an interactive toy, supply a synchronous setup function. The host
owns the animation frame, hand, solver step, traces and rendering.
Here is a complete toy that keeps a depth record and takes a key.

~~~js
const meter = toys.open(({ pool }) => {
  const heights = []
  return {
    afterStep(p) { heights.push(p.height(5, 2.5)) },
    key(code) {
      if (code !== 'KeyC') return false
      heights.length = 0
      return true
    },
    controls: { samples: () => heights.slice() },
    readOnly: ['samples']
  }
}, { paused: true })
meter.advance(.25)
meter.close()
meter.samples().length
~~~

The built-in hoop is available as a set of hooks too. Here is a
four-bead version with a recorder. Keep the stock step and drawing
hooks, extend the controls and keep the load history after closing.

~~~js
const gauge = toys.open(() => {
  const base = toys.beadsToy({ beads: 4, x: 3 })
  const loads = []
  return {
    ...base,
    afterStep(pool) {
      base.afterStep(pool)
      loads.push(base.controls.read().load)
    },
    controls: { ...base.controls, loads: () => loads.slice() },
    readOnly: [...base.readOnly, 'loads']
  }
}, { paused: true })
gauge.advance(.5)
gauge.close()
gauge.loads().length
~~~

### While developing

- Setup receives `{ pool, signal }`. Use that private pool. Register
  outside listeners with `{ signal }` and put other cleanup on abort.
  Reopening a custom extension closes the previous extension before
  calling the new setup, so both can borrow the same part of the page.
  If setup fails in that case, you return to the player. A built-in
  hoop or snapshot can stay open until the incoming hooks and first
  mesh pass validation.
- `toys.watchSpill(pool, collect)` disconnects automatically when a
  toy closes. A receiver attached to the original player has its own
  lifetime. Use the stop function it returns. A failing player receiver
  detaches and leaves the error in `toys.lastError`. The player keeps
  its tick and continues.
- Optional synchronous hooks are `beforeStep(pool)`, `afterStep(pool)`,
  `key(code)` and `mesh(pool)`. Submit a Float32Array of triangles as
  in [beads.js](../../site/freeboard/beads.js), seven entries per vertex
  (x, y, z, red, green, blue, 0). The renderer may ask for geometry
  several times at one tick. Keep motion in the step hooks. While
  paused, a key or control can update the mesh on the next frame.
  `handle.advance(0)` redraws immediately. Return true from `key`
  to consume a shortcut. Editable fields keep their keys.
- To follow the same surface current as the bright flecks, return a
  `drifters` array of private, mutable `{ x, y }` points in metres.
  The player moves them on each accepted substep and removes points
  that leave the water. The hoop uses this for its pink specks.
- The functions in `controls` become methods on the active handle.
  List pure accessors in `readOnly` to use them after close or failure.
  The hoop keeps `read`, `centres`, `specks` and `sample`. Calling
  other custom controls after close throws. An animation error puts the
  toy away. Inspect `handle.error` or `toys.lastError`. A manual
  `advance` also rethrows the error to its caller.
- In Node, import `makeHoop` and `Pool` from the same module. Run
  `rotor.couple(pool)` once just before each `pool.step()`. Use
  `rotor.sample(pool, offset)` for the point readings.

## Check the host

With Playwright available to Node and Chromium installed via Playwright,
run `node examples/freeboard/browser.cjs`. It serves this checkout
inside the browser process. The check parks an interrupted spill with a
later stroke still queued and compares its continuation to an uninterrupted
run. It also checks cleanup, keyboard controls and application console output.
