import assert from 'node:assert/strict';
import { DX, NX, NY, Pool } from '../site/freeboard/fluid.js';
import { observeSweeps } from './transfers.js';
import { limited, reconstruct } from './reconstruct.js';

const cells = NX * NY, litres = 500 * DX * DX;
const field = () => new Float64Array(cells);
const marker = () => new Float64Array(2 * cells);
const total = (dye) => dye.reduce((a, b) => a + b, 0);
const near = (x, y, tolerance = 1e-12) => assert.ok(Math.abs(x - y) < tolerance, `${x} vs ${y}`);

function sweep() {
  return {
    alongX: true,
    dt: DX,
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
    sum += (dye[k] ** 2 + dye[k + cells] ** 2) / (h[k] * litres);
  }
  return sum;
}

Deno.test('both departures and the middle strip partition a sloping donor', () => {
  assert.equal(limited(0, 1, 2), 1);
  assert.equal(limited(2, 1, 0), -1);
  assert.equal(limited(2, 0, 1), 0);
  const s = sweep(), dye = marker();
  dye.set([0, 1, 2]);
  s.mass.set([-1 / 4, 1 / 2]);
  s.depth.set([5 / 4, 1 / 4, 3 / 2]);
  reconstruct(dye, s, marker());
  assert.deepEqual([...dye.slice(0, 3)], [5 / 32, 7 / 32, 2 + 5 / 8]);
  assert.equal(total(dye), 3);
});

Deno.test('bounded concentration can still gain resolved contrast', () => {
  const s = sweep(), dye = marker();
  dye.set([0, 3, 4]);
  s.mass[1] = 1 / 2;
  s.depth.set([1 / 2, 3 / 2], 1);
  const before = moment(dye, s.h);
  const { horizontal, exchange } = reconstruct(dye, s, marker());
  assert.equal(total(dye), 7);
  assert.equal(dye[1], 5 / 4);
  assert.equal(dye[2], 23 / 4);
  assert.ok(dye[2] / s.depth[2] < 4);
  near(horizontal, -1 / (6 * litres));
  assert.equal(exchange, 0);
  near(before - moment(dye, s.depth), horizontal);
});

Deno.test('accepted water preserves a uniform dye and bounds a patch after every sweep', () => {
  const pool = new Pool(Infinity), uniform = marker(), dye = marker(), scratch = marker();
  pool.mx.fill(3);
  pool.sy.fill(-0.192);
  const k = 20 * NX + 35;
  pool.h[k + 1] += 0.2;
  for (let i = 0; i < uniform.length; i++) {
    uniform[i] = litres * pool.h[i % cells];
  }
  for (let j = -2; j <= 2; j++) {
    dye[k + j] = uniform[k + j] * (1 - Math.abs(j) / 3);
  }
  dye[cells + k] = uniform[k] / 3;
  let count = 0, exchange = 0;
  const mg = total(dye);
  pool.step(observeSweeps((s) => {
    count++;
    const before = moment(dye, s.h);
    const loss = reconstruct(dye, s, scratch);
    exchange += loss.exchange;
    near(total(dye), mg);
    near(before - moment(dye, s.depth), loss.horizontal + loss.exchange);
    reconstruct(uniform, s, scratch);
    for (let i = 0; i < uniform.length; i++) {
      const volume = litres * s.depth[i % cells];
      near(uniform[i] / volume, 1);
      assert.ok(dye[i] >= 0 && dye[i] <= volume * (1 + 1e-14));
    }
  }));
  assert.ok(count > 2 && exchange > 0);
});

Deno.test('invalid transfers fail before changing the dye', () => {
  const dye = marker().fill(1), scratch = marker(), before = dye.slice();
  const s = sweep();
  assert.throws(() => reconstruct(dye, s, dye), RangeError);
  s.mass[NX - 1] = 1 / 4;
  assert.throws(() => reconstruct(dye, s, scratch), /wall/);
  s.mass.fill(0);
  s.mass.set([-5 / 8, 5 / 8]);
  assert.throws(() => reconstruct(dye, s, scratch), /Inconsistent/);
  s.depth[0] += 5 / 8;
  assert.throws(() => reconstruct(dye, s, scratch), /Overspent donor in half-column 1/);
  assert.deepEqual(dye, before);
});
