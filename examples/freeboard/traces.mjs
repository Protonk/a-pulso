// node examples/freeboard/traces.mjs
import assert from 'node:assert/strict';
import { DT, DX, mixingAt, NX, NY, Pool, scuff } from '../../site/freeboard/fluid.js';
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
  const bare = new Pool();
  for (const field of ['mx', 'my', 'sy']) {
    bare[field].set(pool[field]);
  }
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

// §2.8. Unlike the two tips, the painted join has no history.
// Give a speck at the initial midpoint its own independent trajectory.
const p = new Pool(), traces = new Traces();
function through(n) {
  while (p.tick < n) {
    p.step(traces);
    traces.illuminate(p);
  }
}

// §2.17. Sample the highest cell in the far half of column 93
// independently of the tip, which moves with the fitted surface current.
function compareRidge(tip) {
  let row = 0;
  for (let j = 1; j < NY / 2; j++) {
    if (p.h[93 + NX * j] > p.h[93 + NX * row]) {
      row = j;
    }
  }
  return { row, tipMm: Math.round(tip.y * 1000), riseMm: Math.round((p.height(tip.x, tip.y) - REST) * 1000) };
}

p.hand.feed(0, 5, 0.72, true, 0);
p.hand.feed(0.2, 5, 2, false, 0);
p.hand.feed(0, 5, 4.28, true, 1);
p.hand.feed(0.2, 5, 3, false, 1);
through(67);
const mark = traces.marks.find((m) => m.id === 1100);
assert.ok(mark);
const start = compareRidge(mark.a);
const witness = midpoint(mark);
traces.drifters.push(witness);
const picture = traces.paint().slice();
assert.ok(picture.some((c) => c > 0));
assert.deepEqual(traces.paint(), picture);
through(83);
assert.ok(traces.marks.includes(mark) && traces.drifters.includes(witness));
const end = compareRidge(mark.a);
assert.deepEqual(start, { row: 34, tipMm: 1892, riseMm: 96 });
assert.deepEqual(end, { row: 24, tipMm: 1932, riseMm: 2 });
console.log('Ridge row, tip position and rise at the tip at ticks 67 and 83', start, end);
const centre = midpoint(mark);
const gap = 1000 * Math.hypot(witness.x - centre.x, witness.y - centre.y);
assert.equal(gap.toFixed(3), '0.028');
console.log('Stroke 1100, distance from midpoint to speck after 16 ticks (mm)', gap);

// No new light from a level pool. Existing marks expire.
p.h.fill(REST + 0.18);
for (const field of [p.mx, p.my, p.sx, p.sy]) {
  field.fill(0);
}
through(230);
assert.equal(traces.marks.length, 0);
assert.ok(traces.paint().every((c) => c === 0));
