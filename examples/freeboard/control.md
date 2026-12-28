# What can we measure in one pool?

Open [Freeboard with toys enabled](https://protonk.github.io/a-pulso/freeboard/?toys)
and use the console, or run these from the repository root with Node 24.

~~~sh
node examples/freeboard/paired.mjs
node examples/freeboard/spill.mjs
~~~

Both experiments use a single evolving pool. The scripts also run audits
that look up the answer afterwards. The contrast is half the difference
between the upper and lower velocities along the chosen axis. Speeds are
in m/s, lengths in metres and times in ticks of 1/120 second.

## Prepare a control

The [earlier test](touch.md) compared a stroke with an untouched copy.
Here the two contacts prepare **two places in one pool**. After six ticks
we test just one of them.

~~~js
const lab = freeboard.toys
const p = lab.paired()
console.log(p.asOfTick, p.receivedTick, p.proposed, p.low, p.high)
console.log(lab.decodeTouch(p.record))
~~~

The contrast at (91,49) at tick 6 was proposed to be −41.183 mm/s.
At tick 7 the three depths give an interval inside [−39.968, −39.831]
mm/s for the value at tick 6. In the record, `still` is the forward
strip at the other station (139,49).

The test depends on a preparation we can justify. The same pair of
neighbouring sweeps acts on both regions, giving up one cell from every
edge with each tick. Two initially equal 17 × 15 rectangles centred one
row ahead of the stations leave equal 5 × 3 rectangles. Each stroke must
miss the other initial rectangle. Both must retain the same gain.

~~~js
lab.paired({x: 4.75, endY: 2.3}) // wider strokes still fit
lab.paired({x: 5, endY: 2.3})    // deliberately throws
~~~

The [numerical test](paired.mjs) also tries choosing a control by matching
readings. A grazing stroke misses all five sensors, then a disturbance
enters across the right edge. The false control gives −8.11 ± 0.63 mm/s
at a station with zero contrast. [Mirror.lean](../Water/Mirror.lean)
gives the precise condition on the sums and outer fluxes, including a
price for departures from equality.

## Read what leaves

No test stroke is needed at the rim. A tagged packet samples the upper
layer as it leaves. Its landing limits its tangential velocity. Combining
that information with the rounded mean left inside after mixing gives a
reading for the **end of the release tick**.

~~~js
const run = lab.spill()
const row = run.readings.find(p => p.asOfTick === 270 &&
  p.record.side === 3 && p.record.lane === 88)
console.log(row, lab.decodeSpill(row.record))
const leaner = lab.spill({signOnly: true})
console.table(leaner.readings.filter(p => p.sign !== null))
~~~

The packet starts on the motion clock at tick 269. The source mean is
recorded at tick 270. Bin 86 receives the packet at tick 416. The
interval [19.49, 102.67] mm/s covers the source contrast of +21.04 mm/s
at 270. By 416 that contrast is −4.65 mm/s.

| Run | Packets | Interval excludes zero | Opposite at arrival | Sign with depths erased | Opposite at arrival |
|---|---:|---:|---:|---:|---:|
| Diagonal strokes, default | 294 | 20 | 20 | 16 | 16 |
| Straight strokes, `{straight: true}` | 916 | 228 | 0 | 188 | 0 |

The straight strokes produce reflected pairs. Counts describe these
particular runs. They are not independent samples. In the diagonal run
the rule “take the sign opposite to the reported mean” succeeds on only
152 of the 294 packets. A return of `null` leaves the sign undecided.

## Can a sign change back before the answer arrives?

Run `node examples/freeboard/expiry.mjs`. The first packet whose interval
excludes zero triggers **one reading around the rim**. For each
dated sign, look up its source in that snapshot. As a separate test,
read the source again at that packet's own arrival.

The snapshot needs two signed readings along each noncorner face. Take the mean
velocity $M$ of the water still inside and the surface velocity $V$ from
the vertex at the face centre. Round each to the nearest mm/s. At zero
contrast the surface would move at $\tfrac{\pi}{2}(\sqrt{2}-1)m$ for
true mean $m$. A surface interval wholly above this prediction for every
allowed $m$ certifies positive contrast. Below it certifies negative
contrast. Overlap leaves the sign undecided. [Surface.sign](../Water/Surface.lean)
checks this rule. The allowances include $2\times10^{-7}$ m/s beyond
rounding for the vertex buffer and $10^{-12}$ m/s for the mean.

| Strokes | First resolved arrival | At this tick, opposite / same / undecided | At individual arrivals, opposite / same / undecided |
|---|---:|---:|---:|
| Diagonal, 0.95 s | 381 | 20 / 0 / 0 | 20 / 0 / 0 |
| Diagonal, 0.94 s | 384 | 14 / 0 / 0 | 13 / 1 / 0 |
| Straight | 354 | 0 / 228 / 0 | 0 / 222 / 6 |

All the corresponding release ticks precede the snapshot. Start the
diagonal return 10 ms earlier than usual. For lane 88 on side 3 the
packet certifies **positive** at 276. The snapshot says
**negative** at 384. At 465 the packet lands and the current sign is
**positive** again. An old sign can agree now even though it failed in
between. Agreement at the sampled dates cannot establish persistence.

This experiment has more information than the packet alone. The surface
reading comes from the input to the shader, before lighting or projection.
Both meters describe the same source column at the same tick. Neither a
glint in a screenshot nor a packet in flight supplies that pair. The
[choice of vertical profile](../Water/README.md#which-way-does-the-top-go)
is essential.

## Use the player’s water

The following observer receives a callback for each eligible packet
released while it is attached. It does not move the hand or pause play.

~~~js
const seen = []
const stop = lab.watchSpill(freeboard.pool, p => seen.push(p), {signOnly: true})
~~~

After a spill, allow time for landing, then use the following.

~~~js
stop()
console.table(seen.filter(p => p.sign !== null))
~~~

A reset creates a new world. Attach a new observer to continue there.
For intervals, omit `signOnly`. To change the recorded mean spacing, pass
`meanQuantum` in m/s. It defaults to 0.001. The allowance travels with
the measurement.

## What the record assumes

- `asOfTick` dates the current and `receivedTick` dates the answer.
  `bound` applies to discounted $Q$ on any common program of the
  extracted periodic shear starting at `asOfTick`.
- The face, lane and departure tick identify a packet until it lands.
  The slot cross-check detects a changed lane with an unchanged slot.
  Swapping whole labels could still invalidate the answer. The decoder
  never receives a layer contrast, packet velocity or exact landing point.
- `decodeSpill` treats the remaining depth and the lost depth as known.
  They also fix the head, hence the travel time in this model. In
  `signOnly` mode neither depth is kept. The arrival tick now bounds the
  possible head and mixing clock. A flight whose lower time bound is
  under 0.9 s gives no sign from this test.
- The bin is ten centimetres wide. Time, displacement and mean tolerances
  allow half a step plus a small numerical allowance. The observer skips
  corners, subdivided ticks and potentially clamped bins. The sign test
  uses the standard crest. [Spill.lean](../Water/Spill.lean) and
  [Transit.lean](../Water/Transit.lean) prove the conditional real
  arithmetic. Browser trajectories, rounding and packet identity are
  assumptions of the application.
