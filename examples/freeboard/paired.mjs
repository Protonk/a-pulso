// Run with node examples/freeboard/paired.mjs.
import assert from 'node:assert/strict';
import { DT, DX, NX, Pool } from '../../site/freeboard/fluid.js';
import { fork, paired } from '../../site/freeboard/toys.js';
import { decodeTouch, prepareTouch } from '../../site/freeboard/touch.js';

const trial = paired();
assert.equal(trial.pool.tick, 7);
assert.equal(trial.asOfTick, 6);
assert.equal(trial.receivedTick, 7);
// A wider footprint at the wrong offset reaches the other preparation.
assert.throws(() => paired({ x: 5, endY: 2.3 }), /separate/);
assert.doesNotThrow(() => paired({ x: 4.75, endY: 2.3 }));
assert.ok(trial.gap < -trial.record.riseError);
assert.ok(trial.missLow > 0.001215 && trial.missHigh < 0.001352);
assert.ok(trial.bound < 0.000227);
assert.deepEqual(decodeTouch(JSON.parse(JSON.stringify(trial.record))), {
  gap: trial.gap,
  eps: trial.eps,
  s: trial.s,
  error: trial.error,
  low: trial.low,
  high: trial.high,
  bound: trial.bound,
});
console.log('Contrast, proposal and interval (m/s)', trial.s, trial.proposed, trial.low, trial.high);

// Independent audit. Replay the preparation in a fresh run to inspect
// the pre-touch fields. No such replay enters paired() or its decoder.
const pool = new Pool();
for (const [slot, x] of [4.75, 7.25].entries()) {
  pool.hand.feed(0, x, 2.7, true, slot);
  pool.hand.feed(5 * DT + DT, x, 2.625, false, slot);
}
for (let t = 0; t < 6; t++) {
  pool.step();
}
const i = 91, j = 49, n = i + NX * j;
for (const field of [pool.h, pool.mx, pool.my, pool.sx, pool.sy]) {
  for (let row = 0; row < 3; row++) {
    for (let col = -2; col <= 2; col++) {
      const k = n + row * NX + col;
      assert.equal(field[k], field[k + 48]);
    }
  }
}
const truth = pool.sy[n] / pool.h[n];
assert.ok(trial.low <= truth && truth <= trial.high);
const before = pool.my[n];
const audit = prepareTouch(pool, trial.proposed, { i, j });
audit.feed(pool);
pool.step({
  afterHand(p) {
    const impulse = (p.my[n] - before) / p.h[n];
    const { target, gain } = trial.record;
    assert.ok(Math.abs(impulse - gain * (target - before / p.h[n] - p.hand.tilt * truth)) < 1e-16);
  },
});
assert.deepEqual(audit.strip(pool, n + 48), trial.record.still);
assert.deepEqual(audit.strip(pool), trial.record.touched);

// A grazing chord starts two columns away. Through tick two even the
// means on all five sensors match. The third tick carries a disturbance
// into the right edge of the strip, invalidating a control chosen by eye.
const bad = new Pool(), a = 96, b = 48, station = a + NX * b;
const x = (a + 2.499) * DX + bad.hand.footprint(1).radius, y = (b + 0.5) * DX;
bad.hand.feed(DT, x, y - DT / 2, true);
bad.hand.feed(2 * DT, x, y + DT / 2);
for (let t = 0; t <= 2; t++) {
  if (t) {
    bad.step();
  }
  for (const k of [station, station - NX, station + NX, station + NX - 1, station + NX + 1]) {
    for (const field of [bad.h, bad.mx, bad.my]) {
      assert.equal(field[k], field[k - 60]);
    }
  }
}
assert.equal(bad.sy[station], 0);
const naive = prepareTouch(bad, 0, { i: a, j: b });
const wait = fork(bad);
wait.step();
const extra = naive.strip(wait)[2] - naive.strip(wait, station - 60)[2];
assert.ok(Math.abs(extra - 4.7e-12) < 1e-15);
naive.feed(bad);
bad.step();
const wrong = naive.report(naive.strip(bad, station - 60), naive.strip(bad));
assert.ok(wrong.high < -0.007);
console.log('False interval from a mismatched control at zero contrast (m/s)', wrong.low, wrong.high);
