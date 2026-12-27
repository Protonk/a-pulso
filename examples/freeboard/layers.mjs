// The pool at release, with its two layers kept or interchanged.
// Run with node examples/freeboard/layers.mjs from the repository root.
import assert from 'node:assert/strict';
import { DT, G, NX, NY, Pool } from '../../site/freeboard/fluid.js';
import { REST, DROP } from '../../site/freeboard/dimensions.js';
import { Runoff } from '../../site/freeboard/runoff.js';
import { exchange, flux } from '../../site/motion.js';

function near(a, b, tolerance = 1e-12) {
  assert.ok(Math.abs(a - b) < tolerance, `${a} vs ${b}`);
}

// Reconstruct the layer averages independently, by integrating cos z and
// cos 3z over each half of a quarter period. Check two different local clocks.
function moments(h, a, b, t) {
  const angle = Math.PI / 4;
  const time = .09 * (REST / h) ** 2 * t;
  const primitive = z => a * Math.exp(-time) * Math.sin(z) + b * Math.exp(-9 * time) * Math.sin(3*z) / 3;
  const top = primitive(angle) / angle;
  const bottom = (primitive(2 * angle) - primitive(angle)) / angle;
  return [h * (top + bottom) / 2, h * (top - bottom) / 2];
}
const column = new Pool();
for (const [i, h, a, b] of [[0, REST, 1, 0], [1, .75, .3, -.9], [2, 1.4, 1, 3]]) {
  column.h[i] = h;
  [column.mx[i], column.sx[i]] = moments(h, a, b, 0);
  [column.my[i], column.sy[i]] = moments(h, b, a, 0);
}
near(column.mx[2], 0);
const initial = column.inspect().energy;
column.mix(.125);
column.mix(.375);
assert.ok(column.inspect().energy < initial && column.mx[2] > 0);
for (const [i, a, b] of [[0, 1, 0], [1, .3, -.9], [2, 1, 3]]) {
  const [x, dx] = moments(column.h[i], a, b, .5), [y, dy] = moments(column.h[i], b, a, .5);
  near(column.mx[i], x); near(column.sx[i], dx);
  near(column.my[i], y); near(column.sy[i], dy);
}

// A countercurrent transports momentum at zero mean. Repartitioning
// preserves the donor's velocity for either sign of the excess.
near(flux(0, 2, 0, .5), 1);
for (const e of [-.2, .2]) {
  const h = 1.2, m = -.6, s = .7, sign = Math.sign(e);
  const after = exchange(h, m, s, e);
  near((m + sign * after) / h, (m + sign * s) / (h + Math.abs(e)));
}
const hand = new Pool();
hand.sx.fill(.08);
hand.my.fill(-.2);
const before = hand.inspect().energy;
hand.hand.push(hand, 5, 2.5, .6, .8, .07, 8);
near(hand.inspect().energy - before, hand.hand.work, 1e-10);
const spill = new Runoff();
spill.emit(0, 0, 0, .001, .42, -.1, .07);
near(spill.exit[0] ** 2, .42 ** 2 + 2 * G * DROP);

// Give the same two strokes and end both contacts before the intervention.
function release() {
  const pool = new Pool();
  pool.hand.feed(0, 5, 4, true);
  pool.hand.feed(.32, 5, 1);
  pool.hand.feed(1.35, 5, 1, true);
  pool.hand.feed(1.67, 5, 4);
  while (pool.tick < 201) pool.step();
  assert.equal(pool.escaped, 0);
  return pool;
}
const kept = release(), swapped = release();
for (let k = 0; k < NX * NY; k++) {
  swapped.sx[k] *= -1;
  swapped.sy[k] *= -1;
}
for (const key of ['h', 'mx', 'my']) assert.deepEqual(swapped[key], kept[key]);
assert.deepEqual(swapped.inspect(), kept.inspect());
const spent = kept.hand.totalImpulse;
const releaseTime = kept.time;
for (const p of [kept, swapped]) {
  while (p.tick * DT < 3.5) p.step();
  assert.equal(p.hand.totalImpulse, spent);
}
const litres = [kept, swapped].map(p => 1000 * p.escaped);
assert.ok(litres[0] > litres[1] + .5 && litres[1] > 6);
console.log('Same depth, mean velocity and energy at', releaseTime, 's.');
console.log('Litres over the rim by 3.5 s. Kept', litres[0].toFixed(3), 'Swapped', litres[1].toFixed(3));
