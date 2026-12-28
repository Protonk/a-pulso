// node examples/freeboard/crossing.mjs
import assert from 'node:assert/strict';
import { clock, slow } from '../../site/motion.js';
import { REST } from '../../site/freeboard/dimensions.js';
import { mixing, NX } from '../../site/freeboard/fluid.js';
import { crossing, DT, Pool, station } from '../../site/freeboard/toys.js';

function near(measured, expected) {
  assert.ok(Math.abs(measured - expected) < 1e-12, `${measured} vs ${expected}`);
}

const reference = crossing(), changed = crossing(0.19);
assert.ok(reference.product < 0 && changed.product > 0);
assert.ok(Math.abs(reference.speeds[3] - changed.speeds[3]) > 0.001);
for (const i of [0, 6]) {
  near(reference.speeds[i], changed.speeds[i]);
}

const span = -Math.expm1(-8 * clock(mixing, 72 * DT, REST));
const nodes = Array.from({ length: 73 }, (_, i) => -Math.expm1(-8 * clock(mixing, i * DT, REST)) / span);
const first = station(95, 47, 'x'), second = station(95, 48, 'x');

// Seed from top velocities at the endpoints, using the inverse of
// Water.surfaceVelocity. Independently check the clocks and both rows
// after each accepted sweep pair, including the dates between samples.
function verify(shift) {
  const run = crossing(shift), grid = new Pool();
  function seed(j, start, end) {
    const fast = (start - end) / span;
    const mean = (start - 4 * fast / 3) * 2 / Math.PI;
    const contrast = (2 * start / Math.PI - (Math.SQRT2 - 1) * mean) / Math.SQRT2;
    grid.mx.fill(REST * mean, j * NX, (j + 1) * NX);
    grid.sx.fill(REST * contrast, j * NX, (j + 1) * NX);
  }
  seed(47, 0.06, -0.18 + shift);
  seed(48, 0.12 - shift, 0.20 - shift);

  let product;
  for (const [tick, z] of nodes.entries()) {
    if (tick) {
      grid.step({
        afterTransport(pool, dt) {
          assert.equal(dt, DT);
          for (const j of [47, 48]) {
            const centre = j * NX + 95;
            for (const k of [centre, centre + 1]) {
              assert.equal(pool.h[k], REST);
              assert.equal(pool.my[k], 0);
              assert.equal(pool.sy[k], 0);
              assert.equal(pool.mx[k], pool.mx[centre]);
              assert.equal(pool.sx[k], pool.sx[centre]);
            }
          }
        },
      });
    }
    const left = first.read(grid).surface, right = second.read(grid).surface;
    const decay = slow(clock(mixing, tick * DT, REST));
    near(left, decay * (0.06 + (shift - 0.24) * z));
    near(right, decay * (0.12 - shift + 0.08 * z));
    const control = (left + z * right) / (1 + z);
    near(control, decay * (0.06 - 0.12 * z + 0.08 * z * z) / (1 + z));
    if (tick % 12 === 0) {
      near(run.control[tick / 12], Math.abs(control));
      near(run.control[tick / 12], reference.control[tick / 12]);
      near(run.speeds[tick / 12], Math.abs((left + z ** 2 * right) / (1 + z ** 2)));
    }
    product = left * right;
  }
  near(run.product, product);
  near(crossing.predict(Object.freeze(run.speeds)), product);
}

for (const shift of [0, 0.02, 0.18, 0.19, 0.2, 0.25]) {
  verify(shift);
}

// No access to the launch or the signs. Include zero samples and a
// global reversal, using cubics outside the toy's one-parameter family.
for (const [a, b, c, d] of [[0, 0, 0, 0], [0, 0.1, -0.5, 0.4], [-1, 2, 1, -0.7], [1, -2, -1, 0.7]]) {
  const speeds = reference.speeds.map((_, i) => {
    const z = nodes[i * 12], t = clock(mixing, i * 12 * DT, REST);
    return Math.abs((a + b * z + c * z ** 2 + d * z ** 3) * Math.exp(-t) / (1 + z ** 2));
  });
  near(crossing.predict(speeds), (a + b) * (c + d) * Math.exp(-2 * clock(mixing, 72 * DT, REST)));
}
assert.throws(() => crossing(-0.01), RangeError);
assert.throws(() => crossing(0.3), RangeError);
assert.throws(() => crossing.predict(reference.speeds.slice(1)), TypeError);
assert.throws(() => crossing.predict(Array(7)), TypeError);
assert.throws(() => crossing.predict([0, 0, 0, 1, 0, 0, 0]), RangeError);
console.log('Same control speeds. Opposite product signs.', reference.product, changed.product);
