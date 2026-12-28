# One cell, two ways to continue

Open [Freeboard with toys enabled](https://protonk.github.io/a-pulso/freeboard/?toys)
and use the browser console. The first stroke starts from rest. Half a
second after an edit, how much of its effect on the current would we
miss if we played back what reached this cell the first time?

~~~js
const lab = freeboard.toys
const a = lab.trial()
const run = lab.compare(a.pool)
console.table(run.change)
lab.show(run.edited)
~~~

`show` pauses ordinary play to display a snapshot inside the rim. Compare
`lab.show(run.base)`. Return with `lab.close()`. The player’s
water is still there. A branch has no downstream puddles or airborne water.

Node 22.7 or later can run both experiments without a browser. The scripts
use the same [JavaScript entry point](../../site/freeboard/toys.js).

~~~sh
node examples/freeboard/station.mjs
node examples/freeboard/exterior.mjs
~~~

## Can a stroke make the difference?

A station measures a single grid cell, by default (163, 48) in the
192 × 96 grid, counting from zero. Its default direction is $y$. With
depth $h$, the velocity averages of the two halves are $m+s$ and $m-s$.
Divide the stored momenta by depth to get $m$ and $s$.

~~~js
const b = lab.trial(lab.strokes.B)
console.table([a.tape.final, b.tape.final])
~~~

Each stroke moves straight along $y$. A goes from 4 to 1 m at $x=5$ m
in 0.32 s. B goes from 0.919 to 4.233 m at $x=4.565$ m in 0.257 s. These
were chosen for a close **local** match at 2.75 s. No impulse reaches
the station directly. The depths differ by 0.805 micrometres, the mean
vectors by 0.0146 mm/s and the signed $y$ contrasts by 61.62 mm/s.
The surrounding water differs, as does the signed surface velocity.
This pair supplies a question. To test the effect of the contrast we
use two copies of A.

## Record, replay, change the recording

~~~js
const probe = lab.station(163, 48, 'y')
const branch = probe.flip(a.pool, .5)
const tape = probe.record(lab.fork(a.pool), 60)
const result = lab.play(probe.read(branch), tape.events)
console.table([tape.final, result])
~~~

- `lab.fork()` copies the current browser pool. `lab.fork(pool)` copies
  a chosen pool. Each owns the hand samples already fed, impulse and work
  reserves, water and sweep parity. Future browser input stays with the page.
- `probe.flip(pool, radius)` makes a private branch and reverses $s$ in
  one direction within a disk in metres. Zero targets one cell. This
  artificial edit preserves layer kinetic energy and can change the
  energy of the reconstructed cosine profile.
- `probe.record(pool, ticks)` advances its argument. Each entry
  `{kind, dm, ds, t}` gives the signed velocity increment and the
  **local** coast time afterwards. Hand, accepted horizontal sweeps
  and spill are separate. The last carries the clock of that mixing
  substep, even when no water escaped. Recordings survive a JSON round trip.
- `lab.play({m,s}, events)` accepts a new start or a modified list.
  `lab.coast(sample, seconds)` keeps the sampled depth fixed.
  `lab.step({m,s}, t)` takes local time directly. Invalid measurements
  and negative times raise errors. Every real coast here is attained.

The [column calculation](../Water/README.md#take-a-recording-back-to-the-library)
gives a fresh periodic reading `G`. For a recording `action` accumulates
the action already spent and `Q` is exp(−action) times `G`. Each kick
costs three times its negative-order size. `raw` adds these charges and
`cost` discounts each by the action spent before the kick. Neither
reading assigns a lifetime to the free-surface pool.

`run.before` and `run.replay` use the **same** half-second recording.
Their discounted readings are 0.971881 and 0.968714. The difference
is below `run.bound` (0.216170) by the common-program comparison.
The charge on that suffix is 0.767776, below the fresh initial reading.
The charge all the way from rest exceeds one. The bound on $Q$ says
nothing about the size of a velocity change or about two different programs.

## What changed in the water?

~~~js
console.table([.1, .5, 1, 2].map(radius =>
  ({ radius, ...lab.compare(a.pool, { radius }).change })))
~~~

`compare` makes both branches. `original` and `live` are the two
recordings. `base` and `edited` are the two final pools. All entries in
`change` are signed mean velocities in m/s, edited minus unedited.
The fixed-depth contrast experiment gives `isolated`. A common recording
gives `playback`, independently predicted from the initial difference
and total clock by `predicted`. The full solver gives `live`.

The following identity holds in real arithmetic.

$$
 \text{live}-\text{playback}
 =\text{clock}+\text{means}+\text{contrasts}.
$$

`clock` propagates the **edited start** under each total clock and
subtracts. To get `means`, play each list from rest with every
`ds` zeroed and subtract. For `contrasts`, zero every `dm` instead.
Each list keeps its own clocks. Thus retiming of later increments
also enters the last two terms. This is an accounting of the recorded
inputs. It does not identify the physical cause of each increment.

| Radius (m) | Playback | Live | Means | Contrasts | Slope |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0.10 | −6.601 | −1.417 | 0.990 | 4.194 | 0.776 |
| 0.50 | −6.601 | −3.136 | 3.308 | 0.157 | 2.755 |
| 1.00 | −6.601 | −3.501 | 3.145 | −0.046 | 2.735 |

Here the units are **mm/s** and the clock term is below 0.001 mm/s in
magnitude. The last column is a competing measurement, excluded from
the sum. Use the two neighbouring heights to estimate the slope,
average the estimates at both ends of each tick, and take a mean
kick of minus gravity times slope times tick length. Use zero contrast
kick and the new depth for mixing. Play these lists from rest and
subtract. The resulting estimate misses much of the narrow edit.

The same approximation predicts the fast component
$r=s-(\sqrt{2}-1)m$ from rest. The hand leaves $r$ unchanged and mixing
multiplies it by $e^{-9t}$ on the local clock. A’s slope estimate has
1.82% relative root mean square error through 2.75 s here, and 27.61%
at (96, 48) under the hand. `tape.slope.events` gives the competing
list. It ignores advection, repartition, overflow and numerical diffusion.

**Can we substitute the estimate?** Retain the measured terminal mean.
Use the height prediction of $r$ to recover the missing contrast.
For A the estimate gives 32.640 mm/s in place of 32.437 mm/s.

~~~js
const guess = lab.play(a.tape.slope.estimate, run.original.events)
console.table([run.before.Q, guess.Q, a.tape.slope.bound])
~~~

The half-second payoff changes from 0.971881 to 0.971889.
`Water.Station.reconstruction_bound` gives a single bound on this
substitution for **every** common program. Here it is 0.000677. This
is a retrospective assessment. Evaluating the bound requires the
actual error in $r$, which the height record alone does not supply.

## Does the grid change the answer?

Try `lab.trial(lab.strokes.A, { dt: lab.DT / 2 })` to halve the solver
tick. The change in the dominant term persists. Changing the grid gives
a different answer. With Node 24, run the [spatial comparison](refine.mjs)
in three fresh processes. The last run advances 460,800 cells per sweep.

~~~sh
for n in 1 3 5; do node examples/freeboard/refine.mjs "$n"; done
~~~

Each process substitutes two grid constants in memory before loading
the solver. Odd factors preserve the station's exact location. The
[worn patch](scuff.mjs) keeps its position and area in metres, covering
1, 9 and 25 cells respectively. At the same 1/600 s tick, with the
original stroke rerun on each grid, the
10 cm edit gives these contributions to the mean in mm/s.

| Grid | Mean increments | Contrast increments | Live minus playback |
| ---: | ---: | ---: | ---: |
| 192 × 96 | 1.283 | 4.073 | 5.356 |
| 576 × 288 | 1.733 | 2.482 | 4.215 |
| 960 × 480 | 1.892 | 1.763 | 3.655 |

The larger contributor switches. The 50 cm edit still gives the larger
role to mean increments on every grid. The finest pool loses 65.74 mL
before the edit. All runs keep the same physical stroke and radius,
but the water arriving at the edit changes with resolution. These are
measurements on three meshes, with no inference to a limiting flow.

## Let the hand make the edit

~~~js
const test = lab.exterior(a.pool, { radius: 1 })
for (let n = 0; n < 120; n++) test.step()
console.table([test.baseline, test.live, test.clamped].map(probe.read))
~~~

Start after the previous stroke ends. A second stroke travels 24 cm in
0.2 s through the station. The live branch computes the impulse. A control
receives those **same momentum increments**, then after each tick the
water outside the disk is replaced by water from the branch without the
second stroke. `test.reach` reports the greatest distance directly
touched, 0.809 m here. After one second the mean changes by 66.145 mm/s
live and 55.819 mm/s in the control. At 2 m the control gives 66.270 mm/s.

The replacement can add or remove water and momentum. It introduces
an edge and is separate from spill accounting. Vary `delay` in seconds
before replacement begins, or set `length: 0` for a null trial. The
question is how much this particular restriction on the surrounding
water changes the answer.
