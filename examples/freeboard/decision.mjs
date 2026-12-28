// node examples/freeboard/decision.mjs
// Can an observer predict that an x momentum will appear without knowing its sign?
import assert from 'node:assert/strict';
import { middle, normalFlux } from '../../site/motion.js';
import { amplitudes, meanSquare } from '../../site/freeboard/reading.js';
import { DX, G, NX } from '../../site/freeboard/fluid.js';
import { DT, fork, Pool, station, twoTaps } from '../../site/freeboard/toys.js';

const i = 97, j = 49, centre = i + NX * j;
const along = station(i, j, 'x'), across = station(i, j, 'y');

const rest = along.read(new Pool());
const original = twoTaps(), mirror = twoTaps(2, 0), symmetric = twoTaps(0, 0);
const first = original.snapshot(), reflected = mirror.snapshot(), control = symmetric.snapshot();
for (const pool of [first, reflected, control]) {
  assert.deepEqual(along.read(pool), rest);
  assert.deepEqual(across.read(pool), rest);
  assert.ok(Math.abs(first.inspect().energy - pool.inspect().energy) < 1e-12);
}
assert.throws(() => twoTaps(2.1), RangeError);
assert.throws(() => original.read(null), RangeError);
assert.throws(() => original.read(-0.26), RangeError);

// At 25 ms admit the two adjacent depths and the unsigned x velocity of
// each layer there. Keep the layer labels. Discard which record is on the left.
function observe(pool) {
  return [centre - 1, centre + 1].map((k) => {
    const h = pool.h[k], m = pool.mx[k], s = pool.sx[k];
    return { h, upper: Math.abs(m + s) / h, lower: Math.abs(m - s) / h };
  }).sort((a, b) => a.h - b.h);
}

// Each layer independently points in or out. With inward positive and a
// resting centre, both normal faces use this same expression from sweep().
function choices({ h, upper, lower }, depth) {
  const speed = Math.max(Math.sqrt(G * depth), Math.max(upper, lower) + Math.sqrt(G * h));
  const alternatives = [];
  for (const u of [upper, -upper]) {
    for (const v of [lower, -lower]) {
      const m = h * middle(u, v), s = h * middle(u, -v);
      const { a, b } = amplitudes(m / h, s / h);
      const normal = normalFlux(G, speed, h, depth, m, 0, h * meanSquare(a, b), 0);
      alternatives.push({ h, m, s, normal });
    }
  }
  return alternatives;
}

// Tick four sweeps x first. Read its scratch value only when the pair of
// sweeps is accepted. Check that the whole tick took a single substep.
function advance(pool) {
  assert.equal(pool.tick, 3);
  const rest = along.read(pool), before = observe(pool);
  let momentum;
  pool.step({
    afterHand(p) {
      assert.deepEqual(along.read(p), rest);
      assert.deepEqual(observe(p), before);
    },
    afterTransport(p, dt) {
      assert.equal(momentum, undefined);
      assert.equal(dt, DT);
      momentum = p.stage.mx[centre];
    },
  });
  assert.ok(Number.isFinite(momentum));
  return { momentum, surface: along.read(pool).surface };
}

// Reconstruct every first-sweep prediction, including sign choices that
// need not arise from two taps. Independently check each in the solver.
// We condition on DT. Tangential velocities can affect the accepted time
// and later sweeps, but never enter this normal flux.
function audit(pool, records) {
  const [a, b] = records.map((face) => choices(face, pool.h[centre]));
  const gaps = [];
  for (const [left, right] of [[a, b], [b, a]]) {
    for (const l of left) {
      for (const r of right) {
        const gap = l.normal - r.normal;
        gaps.push(gap);
        const copy = fork(pool);
        copy.h[centre - 1] = l.h;
        copy.h[centre + 1] = r.h;
        copy.mx[centre - 1] = l.m;
        copy.sx[centre - 1] = l.s;
        copy.mx[centre + 1] = -r.m;
        copy.sx[centre + 1] = -r.s;
        assert.deepEqual(observe(copy), records);
        const { momentum } = advance(copy);
        assert.ok(Math.abs(momentum - DT / DX * gap) < 1e-12);
      }
    }
  }
  assert.equal(gaps.length, 32);
  return gaps;
}

function checkCandidates(trial, pool) {
  const gaps = audit(pool, trial.records);
  const expected = gaps.map((d) => DT / DX * d).sort((a, b) => a - b);
  const got = [...trial.candidates].sort((a, b) => a - b);
  assert.equal(got.length, 32);
  for (const [i, m] of got.entries()) {
    assert.ok(Math.abs(m - expected[i]) < 1e-12);
  }
  return Math.min(...gaps.map(Math.abs));
}

const records = observe(first);
assert.deepEqual(original.records, records);
assert.deepEqual(mirror.records, records);
assert.deepEqual(mirror.candidates, original.candidates);
assert.notDeepEqual(symmetric.records, records);
const gap = checkCandidates(original, first);
assert.ok(Math.abs(DT / DX * gap - 2.874e-6) < 1e-10);
assert.equal(checkCandidates(symmetric, control), 0);

// Turn both layers of one cell in the next row at fixed speed. At the
// endpoints only the sign of x changes. All angles leave the original
// row untouched. These are edited forks, not further two-tap trials.
const east = original.snapshot(0.25), west = original.snapshot(-0.25);
assert.equal(east.inspect().energy, west.inspect().energy);
const positive = original.read(0.25), negative = original.read(-0.25);

// Can the surface finish the tick still to measuring precision? Keep
// the same initial energy as the two edited forks and bracket a cancellation.
let low = -0.25, high = 0.25;
const energy = original.snapshot(low).inspect().energy;
for (let n = 0; n < 40; n++) {
  const x = middle(low, high), pool = original.snapshot(x);
  assert.ok(Math.abs(pool.inspect().energy - energy) < 1e-12);
  assert.deepEqual(observe(pool), records);
  const reading = original.read(x);
  assert.equal(reading.momentum, positive.momentum);
  if (reading.surface < 0) {
    low = x;
  } else {
    high = x;
  }
}
const x = middle(low, high), quiet = original.read(x);
assert.ok(Math.abs(original.read(-0.16587825957).surface) < 1e-12);
assert.equal(quiet.momentum, positive.momentum);
assert.ok(Math.abs(quiet.surface) < 1e-12);
assert.ok(Math.abs(quiet.next) > 0.006);

const a = original.read(), b = mirror.read(), c = symmetric.read();
assert.deepEqual(a, twoTaps().read());
assert.deepEqual(advance(first), { momentum: a.momentum, surface: a.surface });
for (const { momentum } of [a, b]) {
  assert.ok(original.candidates.some((m) => Math.abs(momentum - m) < 1e-12));
}
assert.ok(a.momentum > 0.0015 && b.momentum < -0.0015 && c.momentum === 0);
assert.ok(Math.abs(a.momentum + b.momentum) < 1e-12);
// Surface readings belong to the completed pool ticks. Only the first
// sweep carries the bound from the unsigned observations.
assert.ok(a.surface > 0.001 && b.surface < -0.001 && Math.abs(c.surface) < 1e-12);
assert.equal(positive.momentum, a.momentum);
assert.equal(negative.momentum, a.momentum);
assert.ok(positive.surface > 0.002 && negative.surface < -0.0001);
for (let t = 0; t < 16; t++) {
  control.step();
  assert.ok(Math.abs(along.read(control).surface) < 1e-12);
}

console.log('Unsigned neighbour observations', records);
console.log('Minimum absolute flux difference (m³/s²)', gap);
console.log('Minimum first-sweep |momentum| (m²/s)', DT / DX * gap);
console.log('First-sweep momentum (m²/s), then surface x at ticks four and five (m/s)');
console.table({ first: a, reflected: b, control: c });
console.log('Edited forks of the first trial');
console.table({ east: positive, west: negative, tuned: quiet });
console.log('Tuned neighbour x (m/s)', x);
