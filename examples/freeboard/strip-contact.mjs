// node examples/freeboard/strip-contact.mjs
import assert from 'node:assert/strict';
import { REST, W } from '../../site/freeboard/dimensions.js';
import { modeKick, modeRotorContact, sinePath } from '../../site/freeboard/strip-contact.js';

const near = (x, y, eps = 2e-14) => assert.ok(Math.abs(x - y) <= eps, `${x} vs ${y}`);
const k = Math.PI / W;
const centre = W / 2;

// Keep both walls fixed, including when a direct exponential would overflow.
for (const s of [-Number.MAX_VALUE, -100, -1, 0, 1, 100, Number.MAX_VALUE]) {
  assert.equal(sinePath(0, s), 0);
  assert.equal(sinePath(W, s), W);
  let previous = 0;
  for (let i = 1; i < 128; i++) {
    const x = W * i / 128, y = sinePath(x, s);
    assert.ok(y >= previous && y <= W);
    near(y + sinePath(W - x, -s), W);
    assert.ok(Math.abs(y - x) <= Math.abs(s) + 1e-15);
    previous = y;
  }
}
for (const x of [Number.MIN_VALUE, 1e-80, 0.1, centre, W - 2 ** -50]) {
  assert.equal(sinePath(x, 0), x);
  const d = Math.min(x, W - x);
  // The smallest positive double has a half-angle below floating-point range.
  const toCentre = d < Number.EPSILON
    ? -(Math.log(d) + Math.log(k / 2)) / k
    : Math.asinh(1 / Math.tan(k * d)) / k;
  near(sinePath(x, x > centre ? -toCentre : toCentre), centre, 4e-13);
}
near(sinePath(centre, Math.log(2) / k), 2 * Math.atan(2) / k);
for (const args of [[-0.01, 1], [W + 1, 0], [1, NaN], [0, Infinity], [0, 1, 0], [NaN, 1]]) {
  assert.throws(() => sinePath(...args), RangeError);
}

// One pulse of +1 m/s for 0.75 s and one of −1 m/s for 0.25 s.
// The final current points back, while the signed displacement is forward.
const x = W / 3, finish = sinePath(x, 0.5);
assert.ok(x < finish && finish < sinePath(x, 0.75));
near(sinePath(sinePath(x, 0.75), -0.25), finish);
near(sinePath(sinePath(x, -0.25), 0.75), finish);
near(sinePath(finish, -0.5), x);
near((sinePath(finish, 1e-5) - sinePath(finish, -1e-5)) / 2e-5, Math.sin(k * finish), 1e-10);

// Switch spatial shape at a real event. On the first lobe of sin(2kx)
// both orders stay inside [0,W/2]. Their fixed-site integrals agree.
const first = (a) => sinePath(a, 0.2 / k);
const second = (a) => sinePath(a, 0.25 / k, W / 2);
const forward = second(first(x)), swapped = first(second(x));
near(k * forward, 1.3578737666757335);
near(k * swapped, 1.4278931546955713);
assert.ok(swapped - forward > 0.1);

// A third material point starts halfway between the tips. The line drawn
// through them has a different midpoint once the flow has strained it.
const a = 0.9, b = 3.1, s = 0.7;
const witness = sinePath((a + b) / 2, s);
const drawn = (sinePath(a, s) + sinePath(b, s)) / 2;
assert.ok(witness - drawn > 0.1);
near(sinePath(witness, -s), (a + b) / 2);
console.log('Two pulse orders (m), transported and drawn midpoints (m)', forward, swapped, witness, drawn);

// A prescribed first-mode increment has its own signed work. Unchanged
// height and higher-mode contributions cancel from the energy difference.
for (const velocity of [-1, 0, 0.4]) {
  for (const change of [-0.8, 0, 0.5, 1]) {
    const kick = modeKick(velocity, change);
    near(kick.velocity, velocity + change);
    near(kick.work, REST * (kick.velocity ** 2 - velocity ** 2) / 4);
    near(kick.work + modeKick(kick.velocity, -change).work, 0);
  }
}
assert.ok(modeKick(-1, 0.25).work < 0);
assert.ok(modeKick(1, -2).work === 0);
assert.throws(() => modeKick(1, 0.5, 0), RangeError);
assert.throws(() => modeKick(NaN, 1), RangeError);

// The lever is a parameter of this scalar control. Check angular exchange,
// residual slip and dissipation before any continuous evolution.
const contact = { velocity: 0.4, omega: -0.2, inertia: 0.8, depth: 1.3 };
const { velocity, omega, inertia, depth } = contact;
for (const lever of [-1.9, 0, 1.4]) {
  for (const strength of [0, 0.3, 1]) {
    const result = modeRotorContact({ ...contact, lever, strength });
    near(depth * (result.velocity - velocity) / 2, result.impulse);
    near(inertia * (result.omega - omega) + lever * result.impulse, 0);
    near(lever * result.omega - result.velocity, (1 - strength) * (lever * omega - velocity));
    near(result.waterWork, depth * (result.velocity ** 2 - velocity ** 2) / 4);
    near(result.loss + result.waterWork + inertia * (result.omega ** 2 - omega ** 2) / 2, 0);
    assert.ok(result.loss >= 0);
  }
}
const release = { ...contact, omega: 0, strength: 1, lever: 1 };
assert.ok(modeRotorContact(release).omega > 0);
assert.ok(modeRotorContact({ ...release, lever: -1 }).omega < 0);
for (const invalid of [{ strength: 1.01 }, { strength: -1 }, { inertia: 0 }, { lever: Infinity }]) {
  assert.throws(() => modeRotorContact({ ...release, ...invalid }), RangeError);
}
