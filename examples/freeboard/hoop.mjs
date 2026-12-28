// node examples/freeboard/hoop.mjs   (add --laps for the longer runs)
import assert from 'node:assert/strict';
import { coast, DT, fork, makeHoop, Pool } from '../../site/freeboard/toys.js';
import { tilt } from '../../site/motion.js';
import { DX, NX } from '../../site/freeboard/fluid.js';

const near = (a, b, eps = 1e-10) => assert.ok(Math.abs(a - b) < eps, `${a} vs ${b}`);
const turn = 2 * Math.PI;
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

// A solid rotation fixes the sign, location and scale of the meter.
const test = new Pool();
for (let k = 0; k < test.h.length; k++) {
  test.mx[k] = test.h[k] * (y - (Math.floor(k / NX) + 0.5) * DX);
  test.my[k] = test.h[k] * ((k % NX + 0.5) * DX - x);
}
for (const offset of [0, 0.5]) {
  for (const point of rotor.sample(test, offset)) {
    near(point.mean, 1.75);
    near(point.contact, point.mean);
  }
}
const long = process.argv.includes('--laps');
const laps = long ? 10 : 1;
const pool = new Pool(), hoop = makeHoop();
const torques = [];
for (let i = 0; i < laps; i++) {
  const first = hoop.read(), last = advance(pool, hoop, 720);
  torques.push((last.shaftWork - first.shaftWork) / turn);
  near(last.turns, i + 1);
}
assert.equal(pool.hand.totalImpulse, 0);
assert.equal(pool.escaped, 0);
near(pool.inspect().mass, 56);
console.log('Mean torque each turn', torques);
if (long) {
  assert.ok(torques.at(-1) < 0.8 * torques[0]);
}

// Compare direct release with zeroing the rotor's speed at the same
// position, then holding the axle for various intervals. Reuse the water.
const angle = hoop.read().angle;
const unbraked = fork(pool), free = makeHoop({ angle });
free.free();
const coasting = advance(unbraked, free, 60);
assert.ok(coasting.omega > 0 && coasting.omega < turn / 6);
console.log('Free after half a second', coasting.omega);
for (const wait of long ? [0, 0.25, 0.5, 1, 2, 4, 8] : [0.25, 0.5]) {
  const p = fork(pool), r = makeHoop({ angle });
  r.lock();
  const held = advance(p, r, Math.round(wait / DT));
  near(held.angle, angle % turn);
  assert.equal(held.omega, 0);
  if (wait) {
    assert.ok(held.load < 0 && held.waterWork < 0);
  }
  if (wait === 0.5) {
    const average = (rows) =>
      Object.fromEntries(
        ['mean', 'upper', 'lower', 'surface'].map((key) => [
          key,
          rows.reduce((sum, row) => sum + row[key], 0) / rows.length,
        ]),
      );
    const beads = average(r.sample(p)), gaps = average(r.sample(p, 0.5));
    assert.ok(beads.upper > 0 && beads.lower > 0 && beads.surface < 0 && gaps.surface > 0);
    console.table({ beads, gaps });
    if (!long) {
      const red = r.sample(p)[0];
      const speeds = [0, 1, 2].map((t) => coast(red, t).surface);
      near(red.h, p.height(red.x, red.y));
      near(red.surface, speeds[0]);
      near(red.contact, red.upper / Math.SQRT2 + (1 - 1 / Math.SQRT2) * red.lower);
      const saved = coast(red, 0);
      assert.deepEqual([red.h, saved.a, saved.b].map((v) => v.toFixed(3)), ['1.110', '0.201', '-0.482']);
      near(saved.a, Math.PI * (2 + Math.SQRT2) / 8 * red.contact);
      assert.deepEqual([red.upper, red.lower, red.contact, ...speeds].map((v) => v.toFixed(3)), [
        '0.036',
        '0.424',
        '0.150',
        '-0.282',
        '-0.029',
        '0.074',
      ]);
      console.log('Surface at the red bead, then one and two seconds of mixing alone', speeds);

      // Same surface velocity and depth, with the fast contribution set to zero.
      const m = 2 * red.surface / Math.PI;
      const slowOnly = { h: red.h, m, s: tilt * m };
      const start = coast(slowOnly, 0), end = coast(slowOnly, 2);
      near(start.b, 0);
      near(start.surface, speeds[0]);
      assert.ok(end.surface < 0 && speeds[2] > 0);
      console.log('Slow contribution alone, at zero and two seconds', start.surface, end.surface);
    }
  }
  r.free();
  const a = advance(p, r, 1), b = advance(p, r, 59);
  assert.ok(a.omega > 0 && b.omega > a.omega && b.shaft === 0);
  if (!long) {
    const expected = wait === 0.25 ? ['0.034', '0.308'] : ['0.019', '0.226'];
    assert.deepEqual([a.omega.toFixed(3), b.omega.toFixed(3)], expected);
  }
  console.log('Held (s), release speeds after one tick and half a second', wait, a.omega, b.omega);
}

if (long) {
  // A short counterstroke, then brake to rest and release. The motor
  // does nothing from this point on. Record the first return to +.
  hoop.reverse();
  advance(pool, hoop, 60);
  hoop.lock();
  hoop.free();
  assert.equal(hoop.read().omega, 0);
  let first = 0;
  for (let i = 1; i <= 240; i++) {
    const r = advance(pool, hoop, 1);
    assert.equal(r.shaft, 0);
    if (r.omega > 0 && !first) {
      first = i;
    }
    if ([1, 60, 120, 240].includes(i)) {
      console.log('After counterstroke, tick and speed', i, r.omega);
      assert.equal(Math.sign(r.omega), i < 120 ? -1 : 1);
    }
  }
  console.log('First positive tick', first);
}
