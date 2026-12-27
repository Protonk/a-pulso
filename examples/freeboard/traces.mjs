// node examples/freeboard/traces.mjs
// Follow a real mark in the two-stroke collision. Use rounded positions
// and means for the reading. Keep the full state for a separate audit.
import assert from 'node:assert/strict';
import { DT, DX, NX, Pool } from '../../site/freeboard/fluid.js';
import { Traces } from '../../site/freeboard/traces.js';
import { surfaceVelocity } from '../../site/motion.js';
import { REST } from '../../site/freeboard/dimensions.js';

const p = new Pool(), traces = new Traces();
const x = 93.5 * DX, y = 36.5 * DX;
const cm = (z) => Math.round(z * 100) / 100;
const mm = (z) => Math.round(z * 1000) / 1000;
const advance = () => {
  p.step();
  traces.advance(p);
};
const through = (n) => {
  while (p.tick < n) {
    advance();
  }
};

// Highest sample along the far half of this section, interpolated by
// the quadratic through the maximum and its two neighbours.
function ridge() {
  const h = (j) => p.height(x, (j + 0.5) * DX);
  let j = 0;
  for (let i = 1; i < 48; i++) {
    if (h(i) > h(j)) {
      j = i;
    }
  }
  assert.ok(j > 0 && j < 47);
  return (j + 0.5 + 0.5 * (h(j - 1) - h(j + 1)) / (h(j - 1) + h(j + 1) - 2 * h(j))) * DX;
}
p.hand.feed(0, 5, 0.72, true, 0);
p.hand.feed(0.2, 5, 2, false, 0);
p.hand.feed(0, 5, 4.28, true, 1);
p.hand.feed(0.2, 5, 3, false, 1);
through(67);
const y0 = ridge();
const distance = (m) => (m.a.x - x) ** 2 + (m.a.y - y) ** 2;
const mark = traces.marks.filter((m) => m.age > 0.06 && m.age + 16 * DT < m.life)
  .sort((a, b) => distance(a) - distance(b))[0];
assert.ok(mark && distance(mark) < DX * DX);
const start = { ...mark.a };
const rise = (a) => p.height(a.x, a.y) - REST;
const z0 = rise(start);
let mean = 0, exact = 0, contrast = 0;
const picture = traces.paint().slice();
assert.ok(picture.some((c) => c > 0));
assert.deepEqual(traces.paint(), picture);

for (let i = 0; i < 16; i++) {
  const { x, y } = mark.a;
  p.step();
  const h = p.height(x, y), m = p.sample(p.my, x, y) / h, s = p.sample(p.sy, x, y) / h;
  mean += DT * mm(m);
  exact += DT * m;
  contrast += DT * s;
  traces.advance(p);
  assert.ok(traces.marks.includes(mark));
  assert.ok(Math.abs(mark.a.y - y - DT * surfaceVelocity(m, s)) < 1e-12);
}
const end = mark.a, y1 = ridge(), z1 = rise(end);
const delta = cm(end.y) - cm(start.y);
// Water.Surface.along followed by Water.Surface.sign.
const limit = surfaceVelocity(mean + 16 * DT * (0.0005 + 1e-12), 0) + 0.01 + 1e-12;
assert.ok(delta > limit);
assert.ok(contrast > 0 && Math.abs(surfaceVelocity(exact, contrast) - (end.y - start.y)) < 1e-12);
assert.ok(y1 < y0 && end.y > start.y && z1 < z0 && mean < 0);
console.log('Ridge y, mark y, rise at mark (m)', [y0, start.y, z0], [y1, end.y, z1]);
console.log(
  'Rounded displacement, threshold, integrated mean, audited contrast (m)',
  delta,
  limit,
  mean,
  contrast,
);

// No motion or new light from a high, level pool. Existing marks expire.
p.h.fill(REST + 0.18);
for (const field of [p.mx, p.my, p.sx, p.sy]) {
  field.fill(0);
}
through(230);
assert.equal(traces.marks.length, 0);
assert.ok(traces.paint().every((c) => c === 0));
assert.equal(p.h[36 * NX + 93], REST + 0.18);
