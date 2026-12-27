// Run with node examples/freeboard/touch.mjs. Only the final checks see
// the simulated contrast. Both experimental targets come from readings.
import assert from 'node:assert/strict';
import {
  decodeTouch,
  fork,
  matched,
  play,
  Pool,
  station,
  strokes,
  touch,
  trial,
} from '../../site/freeboard/toys.js';

function passive(quantum) {
  const [a, b] = matched(quantum);
  assert.equal(a.history.length, 129);
  assert.equal(a.history[0].length, 7);
  assert.deepEqual(a.history, b.history);
  assert.equal(a.proposed, b.proposed);
  assert.deepEqual(a.waiting, b.waiting);
  return [a, b];
}

function compare(runs, proposed) {
  const pair = runs.map(({ pool, options, waiting }) => {
    const t = touch(pool, proposed, options);
    assert.equal(pool.tick, 128);
    assert.deepEqual(t.record.still, [waiting[3], waiting[2], waiting[4]]);
    const decoded = decodeTouch(JSON.parse(JSON.stringify(t.record)));
    for (const [key, value] of Object.entries(decoded)) {
      assert.equal(t[key], value);
    }
    return t;
  });
  // The only new information in the comparison is the touched strip.
  const control = ({ record: { touched: _touched, ...other } }) => other;
  assert.deepEqual(control(pair[0]), control(pair[1]));
  return pair;
}

const runs = passive(1e-13);
const first = compare(runs, runs[0].proposed);
const [a, b] = first;
assert.ok(a.high < b.low);
assert.ok(a.missLow > 0.001051 && a.missHigh < 0.001154);
assert.ok(b.missLow > 0.000862 && b.missHigh < 0.000959);
assert.ok(a.bound < 0.000170 && b.bound < 0.000162);
// Put a round number in the gap. Restart at the original observation time.
const mid = Math.round((a.high + b.low) * 5e4) / 1e5;
assert.ok(a.high < mid && mid < b.low);
const second = compare(runs, mid);
assert.ok(second[0].gap > second[0].record.riseError);
assert.ok(second[1].gap < -second[1].record.riseError);
console.log(
  'Matching records through tick 129. Proposal and second test (mm/s)',
  runs[0].proposed * 1000,
  mid * 1000,
);
console.table(first.map((t, i) => ({
  'rise (pm)': t.gap * 1e12,
  'contrast (mm/s)': t.s * 1000,
  'radius (mm/s)': t.error * 1000,
  'price on Q': t.bound,
  'second rise (pm)': second[i].gap * 1e12,
})));

const coarser = passive(1e-12);
const [x, y] = compare(coarser, coarser[0].proposed);
assert.ok(x.high >= y.low && y.high >= x.low);
for (const t of compare(coarser, mid)) {
  assert.ok(Math.abs(t.gap) <= t.record.riseError);
}

// Only now open the boxes and audit the readings against the solver.
const probe = station(96, 32);
const truth = runs.map((run) => probe.read(run.pool));
const half = Math.abs(truth[0].s - truth[1].s) / 2;
console.log('Half the separation (mm/s)', 1000 * half);
assert.ok(half > 0.00009604);
const suffix = probe.record(fork(runs[0].pool), 30).events;
for (const pair of [first, second]) {
  pair.forEach((t, i) => {
    assert.ok(t.low <= truth[i].s && truth[i].s <= t.high);
    assert.ok(t.error < half);
    for (const events of [[], suffix]) {
      const actual = play(truth[i], events);
      const predicted = play({ m: t.record.m, s: t.s }, events);
      assert.ok(Math.abs(actual.Q - predicted.Q) <= t.bound);
    }
  });
}

// Reuse the test at the stations of the previous experiment, then rotate
// the stencil on the next tick. A near balance can be inconclusive.
for (const [stroke, i] of [[strokes.A, 163], [strokes.B, 163], [strokes.A, 96]]) {
  const { pool, tape } = trial(stroke, { probe: station(i, 48) });
  const t = touch(pool, tape.slope.estimate.s, { i });
  assert.ok(t.low <= tape.final.s && tape.final.s <= t.high);
  if (stroke === strokes.A && i === 163) {
    assert.equal(t.missLow, 0);
  }
  pool.step();
  assert.throws(() => touch(pool, 0), /sweep/);
  const u = touch(pool, 0, { i, axis: 'x' });
  const s = station(i, 48, 'x').read(pool).s;
  assert.ok(u.low <= s && s <= u.high);
}
assert.throws(() => decodeTouch({ ...a.record, H: 2 * a.record.h }), /wave speed/);
assert.throws(() => decodeTouch({ ...a.record, gain: 0 }), /calibration/);
const spent = new Pool();
spent.hand.impulse = 6.5;
assert.throws(() => touch(spent, 0), /reserve|clipped/);
const moving = new Pool();
moving.hand.feed(0, 5, 4, true);
moving.hand.feed(0.32, 5, 1);
assert.throws(() => touch(moving, 0), /Finish/);
console.log('Tests with coarser meters, both sweep directions and rejected readings passed.');
