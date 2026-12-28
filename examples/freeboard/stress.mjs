// node examples/freeboard/stress.mjs
import assert from 'node:assert/strict';
import { stress } from '../../site/freeboard/toys.js';
import { DX } from '../../site/freeboard/fluid.js';
import { REST } from '../../site/freeboard/dimensions.js';

const trial = stress(), { fitted, shifted, slabs, profile, refit, dt } = trial;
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
for (const key of ['a', 'b', 'c']) {
  near(fitted.left[key] + fitted.right[key], shifted.left[key] + shifted.right[key]);
}
const scale = dt / DX * REST / 2;
near(fitted.predicted, scale * Math.PI ** 2 * (5 - 4 * Math.SQRT2) / 32);
near(shifted.predicted, scale * Math.PI ** 2 * (89 - 55 * Math.SQRT2) / 1088);
assert.ok(fitted.predicted < 0 && shifted.predicted > 0);
assert.equal(slabs[0].first, 0);
near(profile[0].first, fitted.predicted);
assert.ok(slabs[0].mixed > 0 && profile[0].mixed < 0);

function audit(run) {
  for (const loss of [run.waterError, run.momentumError, run.exchangeError]) {
    near(loss, 0);
  }
}
function compare(pool, strip) {
  audit(strip);
  for (const [i, { first, mixed }] of pool.entries()) {
    near(first, strip.history[i].first);
    near(mixed, strip.history[i].mixed);
  }
}

compare(profile, refit.local);
audit(refit.fixed);
for (const p of [fitted, shifted]) {
  const [a, b] = averages(p.left), [c, d] = averages(p.right);
  near(a, 1);
  near(b, 0);
  near(c, 0);
  near(d, -1);
  compare(slabs, p.runs[0].local);
  console.log('Mean squares, predicted incoming momentum', p.squares, p.predicted);
  console.log('Layers, first sweep at fixed and local speeds, mixed at tick 8 at fixed and local speeds');
  for (const { n, fixed, local } of p.runs) {
    audit(fixed);
    audit(local);
    const x = fixed.history[0], y = local.history[0];
    // Water.Collision.received_eq includes unequal numerical speeds.
    near(y.first - x.first, scale * y.speedGap / 2);
    if (n > 2) {
      assert.ok(x.first * p.predicted > 0 && y.first * p.predicted > 0);
    }
    console.log(n, x.first, y.first, fixed.history.at(-1).mixed, local.history.at(-1).mixed);
  }
  near(p.runs.at(-1).fixed.history[0].first, p.predicted, 0.000003);
}

// With a shared speed on every face, refitting the two moments after
// every step changes the direction at tick seven in this calculation.
for (const mode of ['fixed', 'local']) {
  assert.ok(refit[mode].history[5].mixed < 0 && refit[mode].history[6].mixed > 0);
  for (const run of fitted.runs.slice(-3)) {
    assert.ok(run[mode].history[6].mixed < 0);
  }
}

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
