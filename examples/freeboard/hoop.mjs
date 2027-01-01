// node examples/freeboard/hoop.mjs
import assert from 'node:assert/strict';
import { DT, DX, mixing, NX, Pool } from '../../site/freeboard/fluid.js';
import { makeHoop } from '../../site/freeboard/hoop.js';
import { amplitudes } from '../../site/freeboard/reading.js';
import { clock, fast, slow } from '../../site/motion.js';

const near = (a, b, eps = 1e-10) => assert.ok(Math.abs(a - b) < eps, `${a} vs ${b}`);
function advance(pool, hoop, ticks) {
  for (let i = 0; i < ticks; i++) {
    hoop.couple(pool);
    pool.step();
  }
  return hoop.read();
}

// Isolate one exchange before the water reaches the walls or bed.
function momentum(p, x, y) {
  let l = 0;
  for (let k = 0; k < p.h.length; k++) {
    l += ((k % NX + 0.5) * DX - x) * p.my[k] - ((Math.floor(k / NX) + 0.5) * DX - y) * p.mx[k];
  }
  return l * DX * DX;
}
const x = 3, y = 2.3, inertia = 0.8;
const water = new Pool(), rotor = makeHoop({ x, y, inertia, beads: 4 });
water.hand.feed(0, 2, 2, true);
water.hand.feed(0.1, 3, 4);
advance(water, rotor, 60);
for (const change of [rotor.power, rotor.free, rotor.lock, rotor.free, rotor.reverse]) {
  const old = rotor.read();
  change();
  const before = rotor.read(), L = momentum(water, x, y), E = water.inspect().energy;
  near(before.kinetic - old.kinetic, before.switchWork - old.switchWork);
  rotor.couple(water);
  const after = rotor.read();
  const dE = water.inspect().energy - E, dL = momentum(water, x, y) - L;
  near(dL, after.load * DT);
  near(dL + inertia * (after.omega - before.omega), after.shaft * DT);
  near(dE, after.waterWork - before.waterWork);
  near(after.power * DT, after.shaftWork - before.shaftWork);
  assert.ok(dE + after.kinetic - before.kinetic <= after.power * DT + 1e-12);
  if (after.mode === 'locked') {
    assert.ok(after.omega === 0 && dE < 0);
  }
  if (after.mode === 'free') {
    assert.equal(after.shaft, 0);
  }
}
assert.throws(() => makeHoop({ radius: 2.5 }), RangeError);
assert.throws(() => makeHoop({ beads: 40 }), RangeError);
assert.throws(() => rotor.power(NaN), RangeError);
const still = new Pool();
for (const mode of ['free', 'locked']) {
  advance(still, makeHoop({ mode }), 3);
  assert.equal(still.inspect().energy, 0);
}

// §2.2. Brake after one powered turn, wait half a second and release.
const pool = new Pool(), hoop = makeHoop();
near(advance(pool, hoop, 720).turns, 1);
hoop.lock();
assert.equal(advance(pool, hoop, 60).omega, 0);
const red = hoop.sample(pool)[0];
near(red.contact, red.upper / Math.SQRT2 + (1 - 1 / Math.SQRT2) * red.lower);
const readings = [red.upper, red.lower, red.contact, red.surface];
assert.deepEqual(readings.map((v) => v.toFixed(3)), ['0.036', '0.424', '0.150', '-0.282']);
hoop.free();
const released = advance(pool, hoop, 60);
assert.equal(released.shaft, 0);
assert.equal(released.omega.toFixed(3), '0.226');
near(pool.inspect().mass, 56);
console.log('Layer, contact and surface readings (m/s), released speed (rad/s)', readings, released.omega);

// §2.3. Mix just that saved column at its recorded depth.
const { a, b } = amplitudes(red.m, red.s);
near(a, Math.PI * (2 + Math.SQRT2) / 8 * red.contact);
const speeds = [0, 1, 2].map((seconds) => {
  const t = clock(mixing, seconds, red.h);
  return a * slow(t) + b * fast(t);
});
near(speeds[0], red.surface);
assert.deepEqual(speeds.map((v) => v.toFixed(3)), ['-0.282', '-0.029', '0.074']);
console.log('Isolated surface at zero, one and two seconds (m/s)', speeds);
