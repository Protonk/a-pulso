import assert from 'node:assert/strict';
import { DT, DX, NX, NY } from '../site/freeboard/fluid.js';
import { CornerPool, covariance, FittedPool, JointPool } from './joint.js';
import { edge, turn } from './torque.js';
import { wall } from './wall.js';

const near = (x, y) => assert.ok(Math.abs(x - y) < 1e-11, `${x} vs ${y}`);

Deno.test('a corner cancels the strip term and leaves both donor and wall torque visible', () => {
  for (const name of ['slip', 'shear', 'normal', 'pressure']) {
    const row = wall(name);
    near(row.error, 0);
    near(row.corner, row.joint);
    near(row.fitted - row.corner, row.covariance);
    if (name === 'slip' || name === 'shear') {
      assert.ok(Math.abs(row.donor) > 0.01 && Math.abs(row.covariance) > 0.00001);
    } else {
      assert.ok(Math.abs(row.corner) > 0.1);
    }
  }
});

// Use two nonzero momentum components, no layer contrast, and one
// pulse per run. Deposit its quarter share at each adjacent *interior*
// vertex. Distribute half from there to each of four incident faces.
function pulse(k, Water) {
  const p = new Water(Infinity, DT / 4);
  p.h.fill(1);
  p.mx[k] = 0.35;
  p.my[k] = 0.45;
  let state;
  p.step({
    afterTransport({ h, mx, my, sx, sy }, dt) {
      assert.equal(dt, DT / 4);
      state = { h: h.slice(), mx: mx.slice(), my: my.slice(), sx: sx.slice(), sy: sy.slice() };
    },
  });
  return state;
}

Deno.test('the shared vertex sends the correct two stress components even at a physical corner', () => {
  const { mean, contrast } = covariance(1, 0.35, 0.45, 0, 0);
  for (const k of [0, NX - 1, NX * NY - 1, NX * (NY - 1), NX * 12, 9 * NX + 33]) {
    const plain = pulse(k, JointPool), fitted = pulse(k, CornerPool);
    const x = new Float64Array(NX * NY), y = new Float64Array(NX * NY);
    assert.deepEqual(fitted.h, plain.h);
    for (const a of [k % NX, k % NX + 1]) {
      for (const b of [Math.floor(k / NX), Math.floor(k / NX) + 1]) {
        if (a && a < NX && b && b < NY) {
          const i = (b - 1) * NX + a - 1;
          x[i] += 1 / 8;
          x[i + NX] += 1 / 8;
          y[i] += 1 / 8;
          y[i + 1] += 1 / 8;
        }
      }
    }
    let spin = 0;
    const ratio = DT / (4 * DX);
    for (let i = 0; i < x.length; i++) {
      const l = i % NX ? x[i - 1] : 0, r = x[i], t = i < NX ? 0 : y[i - NX], b = y[i];
      near(fitted.mx[i] - plain.mx[i], ratio * mean * (t - b));
      near(fitted.my[i] - plain.my[i], ratio * mean * (l - r));
      near(fitted.sx[i] - plain.sx[i], ratio * contrast * (t - b));
      near(fitted.sy[i] - plain.sy[i], ratio * contrast * (l - r));
      spin += turn(i % NX, Math.floor(i / NX), l, r, t, b);
    }
    near(spin, 0);
  }
});

Deno.test('face offsets cancel the orbital moment even when no vertex can represent the transfers', () => {
  // Each row holds (-1,-1) at left and (1,1) at right.
  const cells = [[0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 0]];
  let orbital = 0, local = 0;
  for (const [k, args] of cells.entries()) {
    orbital += turn(k % 2, Math.floor(k / 2), ...args);
    local += edge(...args);
  }
  assert.equal(orbital, -2);
  assert.equal(local, 2);
});

Deno.test('alternating rows are invisible to the shared corners', () => {
  function read(Water) {
    const pool = new Water(Infinity, DT / 4);
    pool.h.fill(1);
    for (let k = 0; k < NX * NY; k++) {
      pool.mx[k] = 0.35;
      pool.my[k] = Math.floor(k / NX) % 2 ? 0.45 : -0.45;
    }
    pool.step();
    return pool.my;
  }
  const plain = read(JointPool);
  assert.deepEqual(read(CornerPool), plain);
  assert.notDeepEqual(read(FittedPool), plain);
});
