// node examples/freeboard/scuff.mjs
// Repeat the centred return stroke with and without the worn glaze.
import assert from 'node:assert/strict';
import { clock, fast, slow } from '../../site/motion.js';
import { DX, mixing, mixingAt, NX, NY, scuff } from '../../site/freeboard/fluid.js';
import { coast, play, Pool, station, step, strokes } from '../../site/freeboard/toys.js';

const i = Math.floor(scuff.x / DX), j = Math.floor(scuff.y / DX), k = i + NX * j;
const opposite = NX - 1 - i;
for (let cell = 0; cell < NX * NY; cell++) {
  assert.equal(mixingAt(cell), cell === k ? 1.1 * mixing : mixing);
}

// Each column mixes independently. Replace just this cell's update with
// the ordinary one. At fixed depth the same linear map acts on momenta.
class Smooth extends Pool {
  mix(dt) {
    const { h, mx, my, sx, sy } = this;
    const t = clock(mixing, dt, h[k]);
    const x = step({ m: mx[k], s: sx[k] }, t), y = step({ m: my[k], s: sy[k] }, t);
    super.mix(dt);
    mx[k] = x.m;
    my[k] = y.m;
    sx[k] = x.s;
    sy[k] = y.s;
  }
}

const worn = new Pool(), smooth = new Smooth();
const [x, from, to, duration] = strokes.A;
for (const pool of [worn, smooth]) {
  pool.hand.feed(0, x, from, true);
  pool.hand.feed(duration, x, to);
  pool.hand.feed(1.35, x, to, true);
  pool.hand.feed(1.35 + duration, x, from);
}

// The station must record the faster clock for playback.
const probe = station(i, j, 'x');
const tape = probe.record(worn, 300);
const replay = play(tape.initial, tape.events);
assert.ok(Math.abs(replay.surface - tape.final.surface) < 1e-12);
while (smooth.tick < worn.tick) {
  smooth.step();
}
assert.equal(worn.time, 2.5);

// The second pair lies one row farther into the pool. Both cells there
// have ordinary glaze, but horizontal transport connects them to the rest.
function alongWall(pool, row) {
  const [left, right] = [i, opposite].map((col) => 1000 * station(col, row, 'x').read(pool).surface);
  return { left, right, sum: left + right };
}
console.log('Surface velocity along the far wall at 2.5 s (mm/s)');
for (const [row, expected] of [[j, 0.194], [j + 1, 0.007]]) {
  const control = alongWall(smooth, row), actual = alongWall(worn, row);
  console.log('Row', row, 'smooth', control, 'worn', actual);
  assert.ok(Math.abs(control.sum) < 1e-9);
  assert.ok(Math.abs(actual.sum - expected) < 0.0005);
}

// Start again with two exactly opposite profiles at the same depth.
// Only the local clocks differ. Recover the two amplitudes using the
// sums after one second and two seconds (Water.Surface.opposed_identifies).
const left = probe.read(worn), right = station(opposite, j, 'x').read(worn);
const copy = { h: left.h, m: -left.m, s: -left.s, mixing: right.mixing };
const sum = (t) => coast(left, t).surface + coast(copy, t).surface;
const first = sum(1), second = sum(2);
assert.equal(sum(0), 0);
assert.equal((1000 * first).toFixed(3), '0.357');
assert.equal((1000 * second).toFixed(3), '-0.536');
const t = clock(left.mixing, 1, left.h), s = clock(copy.mixing, 1, copy.h);
const slowSum = slow(t) + slow(s), fastSum = fast(t) + fast(s);
const contribution = (second - fastSum * first) / (slowSum - fastSum);
const a = contribution / (slow(t) - slow(s));
const b = (first - contribution) / (fast(t) - fast(s));
assert.ok(Math.abs(a - left.a) < 1e-12 && Math.abs(b - left.b) < 1e-12);
console.log('Opposite columns (m/s)', { first, second, a, b });

for (const pool of [worn, smooth]) {
  while (pool.time < 3.5) {
    pool.step();
  }
  assert.equal((1000 * pool.escaped).toFixed(3), '8.618');
}
