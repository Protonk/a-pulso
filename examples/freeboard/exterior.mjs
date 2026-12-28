// Run with node examples/freeboard/exterior.mjs from the repository root.
import assert from 'node:assert/strict';
import { DT, NX, Pool } from '../../site/freeboard/fluid.js';
import { exterior } from '../../site/freeboard/exterior.js';

const k = 163 + 48 * NX;
const mean = (p) => p.my[k] / p.h[k];
function sameWater(a, b) {
  for (const key of ['h', 'mx', 'my', 'sx', 'sy']) {
    assert.deepEqual(a[key], b[key]);
  }
}

function trial(dt, options) {
  const pool = new Pool(undefined, dt);
  pool.hand.feed(0, 5, 4, true);
  pool.hand.feed(0.32, 5, 1);
  while (pool.tick < Math.round(2.75 / dt)) {
    pool.step();
  }
  const start = pool.tick;
  const experiment = exterior(pool, options);
  const { live, baseline, clamped } = experiment;
  const free = Math.round((options.delay ?? 0) / dt);
  for (let n = 1; n <= Math.round(1 / dt); n++) {
    experiment.step();
    for (const p of [live, baseline, clamped]) {
      assert.equal(p.tick, start + n);
      assert.equal(p.dt, dt);
      assert.equal(p.escaped, 0);
    }
    if (n === free) {
      sameWater(live, clamped);
    }
  }
  assert.equal(pool.tick, start);
  if (options.length === 0) {
    assert.equal(experiment.reach, 0);
    sameWater(live, baseline);
    sameWater(clamped, baseline);
  } else {
    assert.ok(experiment.reach > 0.8 && experiment.reach < 0.81);
  }
  const delta = (p) => 1000 * (mean(p) - mean(baseline));
  console.log(
    1 / dt,
    options,
    'reach (m)',
    experiment.reach.toFixed(4),
    'live and clamped (mm/s)',
    delta(live).toFixed(3),
    delta(clamped).toFixed(3),
  );
  return [delta(live), delta(clamped)];
}

// The clamp replaces exterior water with the unforced reference at each
// tick. This measures sensitivity to that intervention, including its edge.
for (const [dt, expectedLive, expectedClamp] of [[DT, 66.145, 55.819], [DT / 2, 60.445, 50.072]]) {
  const [live, clamped] = trial(dt, { radius: 1 });
  assert.ok(Math.abs(live - expectedLive) < 0.01);
  assert.ok(Math.abs(clamped - expectedClamp) < 0.01);
}
const [live, wide] = trial(DT, { radius: 2 });
assert.ok(Math.abs(wide - live) < 0.2);
const [, delayed] = trial(DT, { radius: 1, delay: 0.4 });
assert.ok(Math.abs(delayed - 56.031) < 0.01);
trial(DT, { radius: 1, length: 0 });
