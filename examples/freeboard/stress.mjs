// node examples/freeboard/stress.mjs
import assert from 'node:assert/strict';
import { stress } from '../../site/freeboard/stress.js';
import { DX } from '../../site/freeboard/fluid.js';
import { REST } from '../../site/freeboard/dimensions.js';

const trial = stress(), { fitted, halfway, shifted, slabs, profile, refit, dt } = trial;
function near(x, y, eps = 1e-12) {
  assert.ok(Math.abs(x - y) < eps, `${x} vs ${y}`);
}

// Check the profiles by integrating their velocities on each half.
const half = Math.PI / 4;
function averages({ a, b, c }) {
  const at = (x) => a * Math.sin(x) + b / 3 * Math.sin(3 * x) + c / 5 * Math.sin(5 * x);
  return [at(half) / half, (at(2 * half) - at(half)) / half];
}
const total = (p) => p.squares[0] + p.squares[1];
near(total(fitted), total(shifted));
near(total(fitted) - total(halfway), 17 * trial.shift ** 2 / 2);
for (const key of ['a', 'b', 'c']) {
  near(fitted.left[key] + fitted.right[key], shifted.left[key] + shifted.right[key]);
  near(fitted.left[key] + fitted.right[key], halfway.left[key] + halfway.right[key]);
}
const scale = dt / DX * REST / 2;
near(fitted.predicted, scale * Math.PI ** 2 * (5 - 4 * Math.SQRT2) / 32);
near(shifted.predicted, scale * Math.PI ** 2 * (89 - 55 * Math.SQRT2) / 1088);
assert.ok(fitted.predicted < 0 && shifted.predicted > 0);
near(halfway.predicted, scale * Math.PI ** 2 * (259 - 191 * Math.SQRT2) / 2176);
assert.equal(slabs[0].transport, 0);
near(profile[0].transport, fitted.predicted);
assert.ok(slabs[0].mixed > 0 && profile[0].mixed < 0);

function audit(run) {
  for (const loss of [run.waterError, run.momentumError, run.exchangeError, run.fitError]) {
    near(loss, 0);
  }
}
function compare(pool, strip) {
  audit(strip);
  for (const [i, { transport, mixed }] of pool.entries()) {
    near(transport, strip.history[i].transport);
    near(mixed, strip.history[i].mixed);
  }
}

compare(profile, refit.local);
audit(refit.fixed);
for (const p of [fitted, halfway, shifted]) {
  const [a, b] = averages(p.left), [c, d] = averages(p.right);
  near(a, 1);
  near(b, 0);
  near(c, 0);
  near(d, -1);
  compare(slabs, p.runs[0].local);
  console.log('Mean squares, predicted incoming momentum', p.squares, p.predicted);
  console.log('Layers, first sweep at fixed and local speeds');
  for (const { n, fixed, local } of p.runs) {
    audit(fixed);
    audit(local);
    const x = fixed.history[0], y = local.history[0];
    // Water.Collision.received_eq includes unequal numerical speeds.
    near(y.transport - x.transport, scale * y.speedGap / 2);
    if (n > 2) {
      assert.ok(x.transport * p.predicted > 0);
      assert.ok(y.transport * p.predicted * (p === halfway ? -1 : 1) > 0);
    }
    console.log(n, x.transport, y.transport);
  }
  near(p.runs.at(-1).fixed.history[0].transport, p.predicted, 0.000003);
}
// Water.Collision.speed_gap. The observed speed gap exceeds the threshold
// for the continuous-in-depth formula. Check the finite signs separately.
assert.ok(halfway.runs.at(-1).local.history[0].speedGap > Math.PI ** 2 * (191 * Math.SQRT2 - 259) / 1088);

const widths = stress.widths();
for (const { name, width, fixed, local } of widths) {
  if (name !== 'halfway') {
    assert.ok(fixed * trial[name].predicted > 0 && local * trial[name].predicted > 0);
  }
  if (width === 1) {
    const control = trial[name].runs.find(({ n }) => n === 64);
    near(fixed, control.fixed.history[0].transport);
    near(local, control.local.history[0].transport);
  }
}
console.table(widths);

// Compare first positive samples through the turn, at a common physical
// horizon. Do not assume the sign of one particular tick is stable.
for (const divisor of [1, 2, 4]) {
  const rows = stress.turns(divisor);
  for (const { speed, two, refitted, kept } of rows) {
    assert.ok(two > 0 && refitted > 0 && kept > 0);
    if (speed !== 9) {
      assert.ok(kept > refitted && refitted >= two);
    }
  }
  console.log('Tick divisor, first positive readings in units of 1/240 s', divisor, rows);
}
for (const { n, fixed, local } of fitted.runs.slice(-3)) {
  assert.ok(n >= 32);
  for (const run of [fixed, local]) {
    assert.ok(run.history[0].mixed < 0 && run.history.at(-1).mixed > 0);
  }
}
assert.throws(() => stress.turns(0), RangeError);

// Only one column is refitted, once, on the same fine grid.
const pulse = stress.once();
near(pulse.fitError, 0);
assert.ok(pulse.predicted > 0);
near(pulse.left, -pulse.predicted);
near(pulse.middle, 0);
near(pulse.right, pulse.predicted);
assert.ok(pulse.afterMixing > 0);
console.log('One refit after the collision', pulse);

const reflected = stress.once('reflected');
near(reflected.fitError, 0);
for (const key of ['predicted', 'left', 'middle', 'right']) {
  near(reflected[key], pulse[key]);
}
near(reflected.afterMixing, -pulse.afterMixing);
assert.throws(() => stress.once('backward'), RangeError);
console.log('One refit in the reflected collision', reflected);

for (const [delay, divisor] of [[0.75, 1], [1.35, 1], [1.75, 1], [1.35, 2], [1.35, 4]]) {
  const run = stress.returnStroke(delay, divisor);
  for (const r of [run.slabs, run.profile]) {
    near(r.balance, 0, 1e-10);
    assert.ok(r.low > 0 && r.cfl <= 0.76 + 1e-12 && Number.isFinite(r.energy));
    if (delay !== 1.35) {
      assert.equal(r.litres, 0);
    }
  }
  if (delay === 1.35) {
    assert.ok(run.profile.litres > run.slabs.litres && run.slabs.litres > 0);
  }
  console.log(
    'Delay, tick divisor, litres with slabs and fit',
    delay,
    divisor,
    run.slabs.litres,
    run.profile.litres,
  );
}
assert.throws(() => stress.returnStroke(0.1), RangeError);
assert.throws(() => stress.returnStroke(1, 0), RangeError);
