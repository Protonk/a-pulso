// node examples/freeboard/traces.mjs
// Follow a real mark in the two-stroke collision. Use rounded positions
// and means for the reading. Keep the full state for a separate audit.
import assert from 'node:assert/strict';
import { DT, DX, mixingAt, NX, Pool, scuff } from '../../site/freeboard/fluid.js';
import { fork } from '../../site/freeboard/station.js';
import { Traces } from '../../site/freeboard/traces.js';
import { fastMean, slowMean, surfaceVelocity } from '../../site/motion.js';
import { REST } from '../../site/freeboard/dimensions.js';

const midpoint = ({ a, b }) => ({ x: (a.x + b.x) / 2, y: (a.y + b.y) / 2 });

// A current reverses three quarters of the way through the tick. Its
// final sign gives the wrong direction of travel. An orthogonal current
// forces substeps without changing this uniform part of the pool.
for (const mean of [slowMean, fastMean]) {
  assert.equal(mean(0), 1);
  assert.equal(mean(1e-20), 1);
}
for (const speed of [0, 3]) {
  const pool = new Pool(), light = new Traces();
  const tau = 0.09 * DT, a = -1, b = Math.exp(6 * tau);
  const first = a * 2 / Math.PI, third = b * 2 / (3 * Math.PI);
  pool.mx.fill(speed * REST);
  pool.my.fill(REST * (first - third));
  pool.sy.fill(REST * ((Math.SQRT2 - 1) * first + (Math.SQRT2 + 1) * third));
  const tip = { x: 5, y: 2.5 };
  const mark = { age: 0, life: 1, a: { ...tip }, b: { x: tip.x + 0.1, y: tip.y } };
  light.marks.push({ age: 0, life: 1, a: tip, b: { ...tip } }, mark);
  light.drifters.push({ ...tip }, midpoint(mark));
  const bare = fork(pool);
  bare.step();
  pool.step(light);
  for (const field of ['h', 'mx', 'my', 'sx', 'sy']) {
    assert.deepEqual(pool[field], bare[field]);
  }
  assert.equal(pool.dt < DT, speed > 0);
  const k = 96 + NX * 48;
  const final = surfaceVelocity(pool.my[k], pool.sy[k]) / pool.h[k];
  const integral = (a * (1 - Math.exp(-tau)) + b * (1 - Math.exp(-9 * tau)) / 9) / 0.09;
  assert.ok(final < 0 && tip.y > 2.5);
  assert.ok(Math.abs(tip.y - 2.5 - integral) < 1e-13);
  assert.ok(Math.abs(light.marks[0].age - DT) < 1e-15);
  assert.deepEqual(light.marks[0].b, tip);
  assert.deepEqual(light.drifters[0], tip);
  // In this uniform patch the midpoints agree even after a reversal.
  const centre = midpoint(mark), point = light.drifters[1];
  assert.ok(Math.hypot(centre.x - point.x, centre.y - point.y) < 1e-13);
}

// Audit the moving tip with three-point Gauss quadrature of each
// surrounding column's mean and contrast over its local clock.
function meter(pool, x, y, dt) {
  const i = x / DX - 0.5, j = y / DX - 0.5;
  const node = Math.sqrt(3 / 5) / 2;
  let mean = 0, contrast = 0;
  for (const a of [Math.floor(i), Math.floor(i) + 1]) {
    for (const b of [Math.floor(j), Math.floor(j) + 1]) {
      const k = a + b * NX;
      const weight = (1 - Math.abs(i - a)) * (1 - Math.abs(j - b)) / pool.height(x, y);
      const m = pool.my[k], s = pool.sy[k];
      const third = (s - (Math.SQRT2 - 1) * m) / (2 * Math.SQRT2);
      for (const [r, w] of [[0.5 - node, 5 / 18], [0.5, 8 / 18], [0.5 + node, 5 / 18]]) {
        const t = mixingAt(k) * dt * r / pool.h[k] ** 2;
        const u = (m + third) * Math.exp(-t), v = third * Math.exp(-9 * t);
        mean += w * weight * (u - v);
        contrast += w * weight * ((Math.SQRT2 - 1) * u + (Math.SQRT2 + 1) * v);
      }
    }
  }
  return { mean, contrast };
}

// One footprint straddles the worn tile. Each column runs on its own clock.
{
  const pool = new Pool(), light = new Traces();
  pool.my.fill(0.4);
  pool.sy.fill(-0.8);
  const { x, y } = scuff;
  const halfway = { x: x + DX / 2, y }, next = { x: x + DX, y };
  light.drifters.push(halfway, next);
  const { mean, contrast } = meter(pool, halfway.x, y, DT);
  light.afterSpill(pool, DT);
  assert.ok(Math.abs(halfway.y - y - DT * surfaceVelocity(mean, contrast)) < 1e-13);
  assert.ok(halfway.y > next.y);
}

const p = new Pool(), traces = new Traces();
const x = 93.5 * DX, y = 36.5 * DX;
const cm = (z) => Math.round(z * 100) / 100;
const mm = (z) => Math.round(z * 1000) / 1000;
const advance = (observer = traces) => {
  p.step(observer);
  traces.illuminate(p);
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
// Give a third point its own trajectory starting on the painted join.
const witness = midpoint(mark);
traces.drifters.push(witness);
console.log('Tick, mark, tips and speck (m)', p.tick, mark.id, mark.a, mark.b, witness);
const rise = (a) => p.height(a.x, a.y) - REST;
const z0 = rise(start);
let mean = 0, exact = 0, contrast = 0;
const picture = traces.paint().slice();
assert.ok(picture.some((c) => c > 0));
assert.deepEqual(traces.paint(), picture);

const audit = {
  afterSpill(pool, dt) {
    const { x, y } = mark.a;
    const { mean: m, contrast: s } = meter(pool, x, y, dt);
    mean += dt * mm(m);
    exact += dt * m;
    contrast += dt * s;
    traces.afterSpill(pool, dt);
    assert.ok(traces.marks.includes(mark));
    assert.ok(Math.abs(mark.a.y - y - dt * surfaceVelocity(m, s)) < 1e-12);
  },
};
for (let i = 0; i < 16; i++) {
  advance(audit);
}
const end = mark.a, y1 = ridge(), z1 = rise(end);
assert.ok(traces.drifters.includes(witness));
const centre = midpoint(mark);
const gap = Math.hypot(witness.x - centre.x, witness.y - centre.y);
assert.ok(gap > 0.000027 && gap < 0.000029);
console.log('Tick, mark, tips and speck (m)', p.tick, mark.id, mark.a, mark.b, witness);
console.log('Midpoint of the tips and distance to speck (m)', centre, gap);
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
