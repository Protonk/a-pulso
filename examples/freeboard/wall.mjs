// node examples/freeboard/wall.mjs
// Compare the two launches of §2.10 at the right outlet. Extensive
// quantities are per metre of outlet. Keep the three kinds of drop apart.
import assert from 'node:assert/strict';
import { openStrip, sealedStrip } from '../../site/freeboard/toys.js';

const { abs, max } = Math;
function near(x, y, eps = 2e-13) {
  assert.ok(abs(x - y) <= eps, `${x} versus ${y}`);
}

const plus = { height: 0, velocity: [1.56, 0.6, 1, -0.7, -0.9] };
const dry = openStrip({ ...plus, steps: 240 });
const sealed = sealedStrip(plus);
for (let i = 0; i <= dry.steps; i++) {
  const row = dry.at(i);
  assert.equal(row.q, 0);
  assert.equal(row.volume, 0);
  near(row.height, -sealed.at(row.time).height);
}

// A dry grid can miss a release. Use the sealed elevation at the right
// wall, where the standing wave has the opposite sign to its amplitude.
const minus = { height: 0, velocity: [1.56, -0.6, -1, 0.7, 0.9] };
const rim = 0.34903, control = sealedStrip(minus);
const excess = (time) => -control.at(time).height - rim;
assert.ok(excess(47 / 60) < 0 && excess(48 / 60) < 0);
assert.ok(excess(47.5 / 60) > 0.00002);
for (const [hz, expected] of [[60, 0], [240, 3], [960, 12]]) {
  const trial = openStrip({ ...minus, rim, step: 1 / hz, steps: hz });
  let wet = 0;
  for (let i = 0; i <= trial.steps; i++) {
    if (trial.at(i).q > 0) {
      wet++;
    }
  }
  const volume = trial.at(hz).volume;
  assert.equal(wet, expected);
  assert.ok(wet === 0 ? volume === 0 : volume > 0);
  console.log('Narrow opening through 1 s, Hz, wet samples and volume (m²)', hz, wet, volume);
}

function test(modes, hz) {
  const run = openStrip({ modes, step: 1 / hz, steps: 5 * hz });
  const right = run.station(5), left = run.station(0);
  let peak = 0, back = 0, opening = null;
  for (let i = 0; i <= run.steps; i++) {
    const r = run.at(i);
    assert.ok(r.residual < 2e-14);
    near(r.height + r.directDrop + r.memoryDrop + r.returnDrop, r.sealed);
    near(r.incoming ** 2 - r.reflected ** 2, 4 * run.c * r.height * r.q);
    near(right(i).height, r.height);
    near(right(i).flux, r.q);
    near(left(i).flux, 0);
    if (r.q > 0) {
      opening ??= r.time;
      assert.ok(r.withoutPresent > r.q && r.height > run.rim && r.sealed > r.height);
    }
    if (r.time < (opening ?? Infinity) - run.step + run.roundTrip) {
      assert.equal(r.returnDrop, 0);
    }
    assert.ok(r.q >= 0 && r.returnDrop >= 0 && r.memoryDrop >= -1e-15);
    peak = max(peak, r.q);
    back = max(back, r.returnDrop);
  }
  assert.ok(opening > 0.66 && opening < 0.68 && back > 0.0004);
  return { modes, hz, front: run.front, gridFront: run.gridFront, peak, volume: run.at(hz).volume, back };
}

const rows = [8, 16, 32, 64, 128, 256].map((n) => test(n, 240));
console.table(rows);
assert.ok(rows[5].front < 1e-12 && rows[5].back > 0.0004);
const medium = rows[3];
const fine = test(64, 480);
assert.ok(medium.gridFront > fine.gridFront && fine.gridFront > medium.front);
near(medium.volume, 0.00018822, 1e-8);
near(medium.volume, fine.volume, 2e-9);
near(medium.back, fine.back, 3e-6);
const run = openStrip();
const r = run.at(190);
assert.ok(r.q > 0.00136 && r.withoutPresent > 1.07 * r.q);
console.log('At 19/24 s with and without the present term at fixed arrival (m²/s)', r.q, r.withoutPresent);
const short = openStrip({ steps: 190 });
assert.deepEqual(short.at(190), r);
r.q = 0;
assert.deepEqual(run.at(190), short.at(190));

// At the first step only the front interval near the outlet sees
// the release. Integrate there independently of the temporal sum.
const early = openStrip({ velocity: [0.9], rim: 0, step: 0.1, steps: 1 });
const width = early.c * early.step;
let sum = 0;
for (let j = 0; j < 2048; j++) {
  sum += early.station(5 - width * (j + 0.5) / 2048)(1).drop;
}
near(sum * width / 2048, early.at(1).volume, 2e-12);
assert.equal(early.station(5 - 1.01 * width)(1).drop, 0);
assert.throws(() => run.station(-1), RangeError);
assert.throws(() => run.at(1.5), RangeError);
assert.throws(() => openStrip({ height: -0.35 }), RangeError);
assert.throws(() => openStrip({ step: Infinity }), RangeError);
assert.throws(() => openStrip({ steps: 0 }), RangeError);

// The same drop weights act on signed disturbances. Pointwise positivity
// of the weights alone gives no bound on work against a changing sign.
const opts = { modes: 1, velocity: [0.9], rim: 0.19, steps: 240 };
const stride = 40;
const step = openStrip(opts).roundTrip / stride;
const train = openStrip({ ...opts, step });
const weights = train.weights();
assert.ok(weights.every((v) => v >= 0));
// Only the first trip spills. Five trips later the old releases still
// contribute to the reconstructed drop at the outlet.
const late = 5 * stride + 10;
assert.equal(train.at(stride).volume, train.at(train.steps).volume);
assert.ok(train.at(late).returnDrop > 0.001);
let drop = 0;
for (let i = 0; i <= stride; i++) {
  drop += weights[late - i] * train.at(i).q;
}
near(train.station(5)(late).drop, drop);
near(train.at(late).sealed - train.at(late).height, drop);

// Six alternating unit samples, a round trip apart, zero everywhere
// else. Count each earlier sample once as a cause of a later drop.
let total = 0, shortMemory = 0;
for (let j = 0; j < 6; j++) {
  const contribution = (-1) ** j * (6 - j) * weights[j * stride];
  total += contribution;
  if (j < 2) {
    shortMemory += contribution;
  }
}
console.log('Signed work / step, memory shorter than two trips and full history', shortMemory, total);
assert.ok(shortMemory < -0.87 && total > 0.24);
weights.fill(0);
assert.ok(train.weights()[0] > 0);

for (const dt of [1e-4, 1e-6, 1e-8]) {
  const start = openStrip({ height: -0.12, velocity: [0.9], rim: 0.12, step: dt, steps: 1 });
  assert.equal(start.at(0).dropPerFlux, null);
  const reading = start.at(1);
  assert.ok(reading.q > 0);
  near(reading.dropPerFlux, start.weights()[0]);
  near(reading.dropPerFlux, start.direct, 0.36 * dt);
}
