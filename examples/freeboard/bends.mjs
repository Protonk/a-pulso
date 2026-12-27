// node examples/freeboard/bends.mjs
import assert from 'node:assert/strict';
import { makeBends } from '../../site/freeboard/toys.js';

const bends = makeBends();
const open = bends.scan(), first = bends.read();
const second = bends.gap(0), shut = bends.scan();
assert.deepEqual(first, open[220]);
assert.deepEqual(second, shut[220]);
assert.deepEqual(
  [first.left, first.right, first.coherent, second.coherent].map((v) => v.toFixed(4)),
  ['3.1144', '5.8887', '0.4393', '15.2194'],
);

for (const [i, row] of open.entries()) {
  const mirror = open[open.length - 1 - i];
  assert.equal(row.left, mirror.right);
  assert.equal(row.coherent, mirror.coherent);
  assert.equal(row.left, shut[i].left);
  assert.equal(row.right, shut[i].right);
  assert.equal(row.incoherent, shut[i].incoherent);
  assert.ok(row.coherent >= 0 && row.coherent <= 2 * row.incoherent + 1e-12);
}

// Centre blindness, then two distinct gaps giving the same off-axis
// reading. Moving the detector is a different experiment.
const centre = bends.at(0);
assert.equal(centre.coherent, 4 * centre.left);
assert.equal(centre.coherent, bends.gap(8).coherent);
const other = makeBends({ gap: 2 * Math.PI });
assert.ok(Math.abs(other.read().coherent - second.coherent) < 1e-12);
assert.ok(Math.abs(other.at(0.01).coherent - makeBends({ gap: 0, x: 0.01 }).read().coherent) > 1);

// Independent check between displayed samples. Integrate both illuminated
// intervals together, retaining the full coordinate in each phase.
function midpoint(gap, x) {
  const n = 65536, step = Math.PI / n;
  let re = 0, im = 0;
  for (let i = 0; i < n; i++) {
    const u = (i + 0.5) * step, q = gap / 2 + u;
    const phase = (u * u / 2 + Math.cos(u) - 1) / 0.02;
    const pair = 2 * Math.cos(q * x / 0.02);
    re += pair * Math.cos(phase);
    im += pair * Math.sin(phase);
  }
  return (re * re + im * im) * step * step / (2 * Math.PI * 0.02);
}
for (const x of [-0.2, -0.0155, 0, 0.0367, 0.2]) {
  const sample = bends.at(x);
  assert.ok(Math.abs(sample.coherent - midpoint(sample.gap, x)) < 0.00001);
}
open[220].coherent = 0;
assert.deepEqual(makeBends().scan()[220], first);
const before = bends.read();
assert.throws(() => makeBends({ width: 2 }), TypeError);
assert.throws(() => bends.at(-0.201), RangeError);
assert.throws(() => bends.gap(-1), RangeError);
assert.throws(() => bends.gap(NaN), RangeError);
assert.deepEqual(bends.read(), before);
console.table([first, second, centre]);
