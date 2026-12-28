// node examples/freeboard/fifth.mjs
import assert from 'node:assert/strict';
import { fifth } from '../../site/freeboard/toys.js';
import { Extended } from '../../site/freeboard/fifth.js';
import { DX, mixingAt, NX, NY } from '../../site/freeboard/fluid.js';
import { amplitudes } from '../../site/freeboard/reading.js';
import { clock } from '../../site/motion.js';

const near = (a, b) => assert.ok(Math.abs(a - b) < 1e-12, [a, b]);
for (const push of [false, true]) {
  const { initial, finish, isolated, energyError } = fifth({ push });
  near(energyError, 0);
  for (const key of ['h', 'mean', 'upper', 'lower', 'kinetic']) {
    near(initial.gap[key], 0);
  }
  assert.ok(initial.original.surface > 0.26 && initial.alternative.surface < -0.45);
  assert.ok(isolated > 0.018);
  assert.ok(Math.abs(finish.gap.mean - (push ? 0.007102 : 0.006746)) < 1e-6);
  assert.ok(Math.abs(finish.gap.h - (push ? 0.00000994 : 0.00086851)) < 1e-8);
  console.log({ push, isolated, live: finish.gap.mean, rise: finish.gap.h });
}
const first = fifth({ ticks: 1 });
near(first.finish.gap.h, 0);
assert.ok(first.finish.gap.mean > 0);
assert.throws(() => fifth({ ticks: 1.5 }), RangeError);

// Below the lip, check conservation of the carried coefficient during
// transport. Compare every local coast with direct modal decay.
const p = new Extended(Infinity);
function inventory() {
  return p.extra.reduce((s, q, i) => s + DX * DX * q * p.h[i], 0);
}
for (let k = 0; k < p.extra.length; k++) {
  const x = Math.PI * (k % NX + 0.5) / NX, y = Math.PI * (Math.floor(k / NX) + 0.5) / NY;
  p.extra[k] = 0.06 * Math.cos(2 * x) + 0.02 * Math.cos(y);
  p.sx[k] = 0.5 * Math.sin(x);
  p.mx[k] = 2.1 * Math.sin(x);
  p.my[k] = Math.sin(y);
}
let before = inventory(), stages = 0;
const columns = [];
const observer = {
  afterTransport(p, dt) {
    stages++;
    near(inventory(), before);
    columns.length = 0;
    for (let k = 0; k < p.h.length; k++) {
      const h = p.h[k], t = clock(mixingAt(k), dt, h), q = p.extra[k];
      const { a, b } = amplitudes(p.my[k] / h, p.sy[k] / h);
      columns.push([a * Math.exp(-t), (b + 3 * q) * Math.exp(-9 * t), 5 * q * Math.exp(-25 * t)]);
    }
  },
  afterMix(p) {
    before = inventory();
    for (let k = 0; k < p.h.length; k++) {
      const h = p.h[k], q = p.extra[k], { a, b } = amplitudes(p.my[k] / h, p.sy[k] / h);
      const [one, three, five] = columns[k];
      near(a, one);
      near(b + 3 * q, three);
      near(5 * q, five);
    }
  },
};
for (let i = 0; i < 4; i++) {
  p.step(observer);
}
assert.ok(stages > 4);
console.log('Transport inventory and three modal amplitudes checked over', stages, 'substeps');
