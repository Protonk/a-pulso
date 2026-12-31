import assert from 'node:assert/strict';
import { DX, firstLane, NX, NY, Pool, rimCell } from '../site/freeboard/fluid.js';
import { discharge, transport } from './dye.js';
import { observeSweeps } from './transfers.js';

const cells = NX * NY, area = DX * DX, litres = 500 * area;
const field = () => new Float64Array(cells);
const masses = () => new Float64Array(2 * cells);
const total = (values) => values.reduce((a, b) => a + b, 0);
const near = (x, y, tolerance = 1e-12) => assert.ok(Math.abs(x - y) < tolerance, `${x} vs ${y}`);

function row() {
  return {
    alongX: true,
    dt: DX / 8,
    h: field().fill(1),
    depth: field().fill(1),
    mass: field(),
    contrast: field(),
    excess: field(),
  };
}

function moment(dye, h) {
  let sum = 0;
  for (let k = 0; k < cells; k++) {
    sum += (dye[k] ** 2 + dye[k + cells] ** 2) / (litres * h[k]);
  }
  return sum;
}

Deno.test('two cells, a dated second dose and two corner spills', () => {
  const s = row(), right = NX - 1, left = right - 1;
  s.contrast[left] = 1;
  s.excess[left] = -1 / 8;
  s.excess[right] = 1 / 8;
  const dye = masses();
  dye[left] = 1;
  const { horizontal, exchange } = transport(dye, s, masses());
  near(dye[left], 7 / 8);
  near(dye[right], 1 / 9);
  near(dye[right + cells], 1 / 72);
  near(horizontal, 1 / (9 * litres));
  near(exchange, 7 / 64 * (1 + 1 / 81) / litres);
  near(total(dye), 1);

  function oneFace(dye) {
    const h = s.depth.slice();
    let selected = 0;
    for (const depth of [1, 3 / 4]) {
      const volume = depth * area / 8;
      const sends = [191, 192].map((face) => ({ face, cell: right, volume, depth }));
      const before = moment(dye, h), concentration = dye[right] / (depth * litres);
      const { recovered, refill } = discharge(dye, sends);
      selected += recovered[0];
      near(recovered[0], recovered[1]);
      h[right] = 3 * depth / 4;
      near(before - moment(dye, h), refill + 2000 * volume * concentration ** 2);
    }
    return selected;
  }
  dye[right + cells] += 1;
  const late = oneFace(dye);
  near(late, 49 / 1152 + 1 / 16);
  near(total(dye) + 2 * late, 2);

  const early = masses();
  early[left] = early[right + cells] = 1;
  transport(early, s, masses());
  near(oneFace(early), 49 / 1152 + 7 / 128);
});

Deno.test('an empty upper half at a corner refills just once from below', () => {
  const pool = new Pool(), dye = masses(), sends = [];
  pool.h[0] = 3;
  dye[0] = 7;
  dye[cells] = 2;
  pool.out = (side, lane, volume) => {
    const cell = rimCell(side, lane);
    sends.push({ face: firstLane(side) + lane, cell, volume, depth: pool.h[cell] });
  };
  pool.overtop(1);
  assert.equal(pool.h[0], 1.5);
  const { recovered, refill } = discharge(dye, sends);
  assert.deepEqual([...recovered], [3.5, 3.5]);
  assert.equal(dye[0], 1);
  assert.equal(dye[cells], 1);
  assert.equal(refill, 0);
});

// A compact patch has clear water at both ends, so the interior values
// equal those of one periodic sweep. A fractional shift broadens it
// by f(1-f) cell². An exact translation would preserve its width.
Deno.test('uniform current shifts a smooth patch and loses the predicted contrast', () => {
  const s = row(), dye = masses(), f = 1 / 4, centre = 64;
  s.mass.fill(8 * f, 0, NX - 1);
  s.depth[0] -= f;
  s.depth[NX - 1] += f;
  for (let j = -8; j <= 8; j++) {
    dye[centre + j] = 1 + Math.cos(Math.PI * j / 8);
  }
  const before = dye.slice(), amount = total(dye);
  const spread = (m, x) => m.reduce((sum, a, k) => sum + (k - x) ** 2 * a, 0) / amount;
  const { horizontal, exchange } = transport(dye, s, masses());
  near(total(dye), amount);
  near(dye.reduce((sum, a, k) => sum + k * a, 0) / amount, centre + f);
  near(spread(dye, centre + f) - spread(before, centre), f * (1 - f));
  let jumps = 0;
  for (let k = 1; k < NX; k++) {
    jumps += (before[k] - before[k - 1]) ** 2;
  }
  near(horizontal, f * (1 - f) * jumps / litres);
  near(moment(before, s.h) - moment(dye, s.depth), horizontal);
  assert.equal(exchange, 0);
});

Deno.test('rest preserves a patch, moving water preserves a uniform concentration', () => {
  const pool = new Pool(Infinity), dye = masses(), scratch = masses();
  dye[1] = 0.25;
  dye[cells + 6] = 0.5;
  const patch = dye.slice();
  pool.step(observeSweeps((s) => {
    assert.deepEqual(transport(dye, s, scratch), { horizontal: 0, exchange: 0 });
  }));
  assert.deepEqual(dye, patch);

  // A large transverse current rejects the first y trial. Count only
  // the two accepted pairs and check both layers after each sweep.
  const moving = new Pool(Infinity);
  moving.mx.fill(3);
  moving.sy.fill(-0.192);
  dye.fill(2 * litres * moving.h[0]);
  let count = 0;
  moving.step(observeSweeps((s) => {
    count++;
    const { horizontal, exchange } = transport(dye, s, scratch);
    near(horizontal + exchange, 0, 1e-22);
    for (let i = 0; i < dye.length; i++) {
      near(dye[i] / (litres * s.depth[i % cells]), 2);
    }
  }));
  assert.equal(count, 4);
});

Deno.test('contrasts fall by the two mixing losses on real sweeps', () => {
  const pool = new Pool(Infinity), dye = masses(), scratch = masses();
  const k = 20 * NX + 35, mg = litres * pool.h[k];
  dye[k] = mg;
  dye[cells + k - 1] = mg / 3;
  pool.h[k + 1] += 0.2;
  pool.sy[k] = 0.5;
  pool.mx[k] = -0.4;
  const amount = total(dye);
  let horizontal = 0, exchange = 0;
  pool.step(observeSweeps((s) => {
    const before = moment(dye, s.h);
    const loss = transport(dye, s, scratch);
    near(before - moment(dye, s.depth), loss.horizontal + loss.exchange);
    near(amount, total(dye));
    assert.ok(dye.every((m, i) => m >= 0 && m <= litres * s.depth[i % cells] * (1 + 1e-14)));
    horizontal += loss.horizontal;
    exchange += loss.exchange;
  }));
  assert.ok(horizontal > 0 && exchange > 0);
});

Deno.test('invalid transfers leave the last valid masses untouched', () => {
  const dye = masses().fill(1), scratch = masses(), before = dye.slice();
  const s = row();
  assert.throws(() => transport(dye, s, dye), RangeError);
  s.mass[0] = -5;
  s.mass[1] = 5;
  s.depth[0] += 5 / 8;
  // Each face alone can spend 5/8, but their shared donor cannot.
  assert.throws(() => transport(dye, s, scratch), /Overspent donor in half-column 1/);
  assert.deepEqual(dye, before);
  const first = { cell: 0, face: 0, depth: 1, volume: area / 3 };
  const second = { ...first, face: 480 };
  assert.throws(() => discharge(dye, [first, second]), /overspent/);
  assert.throws(() => discharge(dye, [first, first]), RangeError);
  assert.throws(() => discharge(dye, [first, { ...second, depth: 2 }]), RangeError);
  assert.throws(() => discharge(dye, [first, { ...second, face: 1 }]), RangeError);
  assert.deepEqual(dye, before);
  dye[cells] = -1e-20;
  assert.throws(() => discharge(dye, [first]), /Invalid dye/);
  assert.throws(() => transport(dye, row(), scratch), /Invalid dye/);
  assert.equal(dye[cells], -1e-20);
});
