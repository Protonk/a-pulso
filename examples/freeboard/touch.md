# Can a touch check a reconstruction?

The [station](station.md) estimates a current from heights. Usually we
check that estimate by looking up the answer in the solver. Here the water
itself gets a chance to disagree.

Run `node examples/freeboard/touch.mjs` with Node 24, or use the console
at [Freeboard with experiments enabled](https://protonk.github.io/a-pulso/freeboard/?experiment).
Both tests start from copies of the same saved pools. They leave the
player’s water alone.

~~~js
const lab = freeboard.experiment
const pair = lab.matched()
const same = key => JSON.stringify(pair[0][key]) === JSON.stringify(pair[1][key])
console.log(same('history'), same('waiting'), pair[0].proposed)
const test = s => pair.map(({pool, options}) => lab.touch(pool, s, options))
const [a, b] = test(pair[0].proposed)
console.table([a, b], ['gap', 'low', 'high', 'missLow', 'missHigh', 'bound'])
~~~

## What can the reader keep?

At (96, 32) record both components of the mean and five depths every tick
from rest to tick 128. The cells are the station, its two neighbours along
$y$ and the cells on either side of the forward neighbour. Read to the
nearest $10^{-13}$ in metres or m/s. Keep neither the hand log nor the
layer contrast $s$ (half the velocity difference along $y$). The two
histories agree. Even `waiting`, a further tick with no touch, agrees.

Both pools start with stroke A. On each of ticks 127 and 128 two new
contacts move for one tick. The [chords](../../site/freeboard/matched.js)
are scripted inputs to the ordinary hand. We found them by varying their
midpoints, speeds and headings. We estimated the derivative of the 21
reading differences by finite differences, moved in directions preserving
agreement to first order while increasing the contrast gap, then corrected
the residual mismatch. Reproduction needs only the chords.

From the heights through tick 128 the slope calculation gives the same
proposal in both runs, about −225.058 mm/s. After the tests we can audit
the hidden values with `pair.map(p => lab.station(96, 32).read(p.pool).s)`.
They differ by 0.192088 mm/s. Any one interval covering both must have
radius at least 0.09604 mm/s. This obstruction concerns this rounded
record, with these sensors. A reader with the full inputs could replay.

## What can the water add?

Ask the hand for a target velocity close to $m+(\sqrt2-1)s_{\rm proposed}$.
At exact balance the station feels no push. Aim the edge of the fingertip
so it touches only this cell in its row and none ahead. On the next row
sum three depth changes relative to the untreated copy after one tick.
Sideways redistribution inside the three cells cancels. A change in
numerical diffusion can still affect the total. The two starting depths
bound its effect.

`lab.decodeTouch(a.record)` needs only this local measurement and the
calibration. All lengths and velocities are in SI units. The two runs
give the same inputs to this decoder except for `touched`. The recovered
contrast lies in `[low, high]` subject to the measurement allowances.
`missLow` and `missHigh` bound the absolute error of the slope proposal.
`bound` prices the recovered estimate for discounted $Q$ on **any common
program** of the extracted periodic shear. `proposedBound` prices the
original proposal. Neither price estimates the future of the whole pool.

Now pick a value inside the gap between intervals and go back to tick 128.

~~~js
const middle = Math.round((a.high + b.low) * 5e4) / 1e5
console.table(test(middle).map(t => ({
  risePM: t.gap * 1e12, allowancePM: t.record.riseError * 1e12
})))
~~~

The three-depth sums move in opposite directions, about +1.1 and −0.8
picometres, against an allowance of 0.36 pm. This is a numerical reading
far below the display resolution. Try `lab.matched(1e-12)` for a coarser
meter. The first intervals overlap and neither sign clears the allowance.

## Conditions for reuse

- `lab.touch(pool, proposed, {i, j, axis, quantum, allowance})` uses
  the next tick’s first sweep, $y$ on even ticks and $x$ on odd ticks.
  Choose interior cells, with room behind the station for the hand.
  Finish any pending motion. A clipped stroke, subdivided tick or
  excessive depth jump gives no certificate.
- The actual signed target and gain enter the computation. At very low
  or high requested speeds the hand uses a feasible chord. The inversion
  still applies. The exact null test requires an exactly balanced target.
- Each scalar reading gets half a rounding step plus an assumed allowance
  of $10^{-14}$ by default. Six depths enter the signed sum. The
  [real calculation](../Water/Touch.lean) assumes the stated errors cover
  the observations and uses the calibrated stroke. The browser’s arithmetic
  and the [numerical runs](touch.mjs) are outside that proof.
- [The counting argument](../../APulso/Certificates.lean) applies the same
  half-gap test to exact common records in the periodic problem. Those
  histories and these two pools are different constructions.

[Can one pool supply both sides of the test?](control.md) In the next
experiment the second strip comes from the same pool. A different
measurement follows water that leaves through the rim.
