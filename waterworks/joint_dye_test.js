import assert from 'node:assert/strict';
import { test } from 'node:test';
import { DX, NX, NY } from '../site/freeboard/fluid.js';
import { transport } from './dye.js';
import { JointPool } from './joint.js';
import { jointTransport } from './joint_dye.js';
import { reconstruct } from './reconstruct.js';

const cells = NX * NY, centre = 48 * NX + 96;
const field = () => new Float64Array(cells);
const dye = () => new Float64Array(2 * cells);
const total = (a) => a.reduce((sum, x) => sum + x, 0);
const near = (x, y) => assert.ok(Math.abs(x - y) < 1e-12, `${x} vs ${y}`);

function step() {
  const faces = () => ({ mass: field(), contrast: field() });
  return { h: field().fill(1), depth: field().fill(1), excess: field(), dt: DX / 8, x: faces(), y: faces() };
}

// Move signed amounts of doubled layer depth towards increasing indices.
// Both cells get the same face. Update the depth budgets independently.
function send(s, axis, k, upper, lower = upper) {
  const next = k + (axis === 'x' ? 1 : NX);
  const mass = (upper + lower) / 2, contrast = (upper - lower) / 2;
  s[axis].mass[k] = mass * (DX / s.dt);
  s[axis].contrast[k] = contrast * (DX / s.dt);
  s.depth[k] -= mass;
  s.depth[next] += mass;
  s.excess[k] -= contrast;
  s.excess[next] += contrast;
}

test('four exits split one marked donor and its two nonzero slopes', () => {
  const s = step(), k = centre;
  send(s, 'x', k - 1, -1 / 16);
  send(s, 'x', k, 3 / 16);
  send(s, 'y', k - NX, -2 / 16);
  send(s, 'y', k, 4 / 16);
  // Half slopes are +1 and −2 mg. The linear left send is
  // (1/16) × (8 − (6+3)/16) = 119/256 mg. Give the 6/16 that stays
  // the remainder after all four sends.
  const sites = [k, k - 1, k + 1, k - NX, k + NX], initial = [8, 6, 10, 12, 4];
  for (const linear of [false, true]) {
    const m = dye();
    for (const [j, i] of sites.entries()) {
      m[i] = initial[j];
    }
    const expected = linear ? [780, 119, 405, 296, 448] : [768, 128, 384, 256, 512];
    jointTransport(m, s, dye(), linear);
    for (const [j, i] of sites.entries()) {
      near(m[i], (j ? initial[j] : 0) + expected[j] / 256);
    }
    near(total(m), 40);
  }
});

test('opposing flows cancel or exchange once at the provisional concentration', () => {
  for (const linear of [false, true]) {
    for (const [q, upper] of [[1 / 8, 8 / 9], [1 / 4, 1], [3 / 8, 5 / 3]]) {
      const s = step(), m = dye(), k = centre;
      m[k - 1] = 4;
      m[k + cells] = 8;
      send(s, 'x', k - 1, 1 / 4, -1 / 4);
      send(s, 'y', k, q, -q);
      jointTransport(m, s, dye(), linear);
      // Central masses are 1 and 6, in doubled depths 1 ± (1/4 − q).
      // The incoming 1 mg could not take the simultaneous y exit.
      near(m[k], upper);
      near(m[k + cells], 7 - upper);
      near(m[k + NX], 0);
      near(m[k - 1], 3.4);
      near(m[k - 1 + cells], 1.6);
      near(total(m), 12);
    }
  }
});

test('one active direction reduces to the corresponding ordinary dye sweep', () => {
  for (const axis of ['x', 'y']) {
    const s = step(), alongX = axis === 'x', initial = dye();
    for (let k = 0; k < cells; k++) {
      s.depth[k] = s.h[k] = 1 + 0.2 * Math.sin(k);
      initial[k] = s.h[k] * (1 + Math.sin(k * 0.15));
      initial[k + cells] = s.h[k] * (1 + Math.cos(k * 0.34));
    }
    for (let k = 0; k < cells; k++) {
      if (alongX ? k % NX < NX - 1 : k < cells - NX) {
        send(s, axis, k, 0.2 * Math.sin(k), 0.2 * Math.cos(k));
      }
    }
    const single = { ...s, ...s[axis], alongX };
    for (const method of [transport, reconstruct]) {
      const expected = initial.slice(), actual = initial.slice();
      method(expected, single, dye());
      jointTransport(actual, s, dye(), method === reconstruct);
      assert.ok(actual.every((v, i) => Math.abs(v - expected[i]) < 1e-12));
    }
  }
});

test('both methods preserve total dye and concentration bounds on uneven joint water', () => {
  const pool = new JointPool(Infinity);
  const a = dye();
  for (let k = 0; k < cells; k++) {
    const h = 1 + 0.5 * Math.sin(k * 0.8);
    pool.h[k] = h;
    pool.sx[k] = h * Math.sin(k * 0.5);
    pool.sy[k] = h * Math.cos(k * 0.125);
    a[k] = h * (1 + 0.75 * Math.sin(k));
    a[k + cells] = h * (1 + 0.75 * Math.cos(k));
  }
  const initial = total(a), b = a.slice(), scratch = dye();
  pool.step({
    joint(s) {
      for (const m of [a, b]) {
        jointTransport(m, s, scratch, m === b);
        near(total(m) / initial, 1);
        assert.ok(m.every((v, i) => {
          const c = v / s.depth[i % cells];
          return c >= 0.25 - 1e-12 && c <= 1.75 + 1e-12;
        }));
      }
    },
  });
  assert.ok(a.some((v, i) => Math.abs(v - b[i]) > 0.001));
});

test('incoming water cannot cover an overspend and a late wall fault leaves the dye intact', () => {
  for (const linear of [false, true]) {
    const k = centre, m = dye(), scratch = dye();
    m[k] = 1;
    const before = m.slice();
    for (const amount of [1 / 4, 5 / 16]) {
      const s = step();
      send(s, 'x', k - 1, -3 / 8, 0);
      send(s, 'x', k, 3 / 8, 0);
      send(s, 'y', k - NX, -amount, 0);
      send(s, 'y', k, -1 / 4, 0);
      assert.ok(s.depth[k] + s.excess[k] > 0);
      if (amount === 1 / 4) {
        const exact = m.slice();
        jointTransport(exact, s, scratch, linear);
        near(exact[k], 0);
        near(total(exact), 1);
      } else {
        assert.throws(() => jointTransport(m, s, scratch, linear), /donor/);
        assert.deepEqual(m, before);
      }
    }
    for (const axis of ['x', 'y']) {
      const s = step();
      send(s, 'x', k, 1 / 4);
      s[axis].contrast[cells - 1] = 0.01;
      assert.throws(() => jointTransport(m, s, scratch, linear), /face/);
      assert.deepEqual(m, before);
    }
  }
});
