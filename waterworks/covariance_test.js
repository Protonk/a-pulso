import assert from 'node:assert/strict';
import { DT, DX, NX, NY } from '../site/freeboard/fluid.js';
import { covariance, FittedPool, JointPool } from './joint.js';

const near = (x, y) => assert.ok(Math.abs(x - y) < 1e-12, `${x} vs ${y}`);

// Integrate the profiles directly, independent of the fit and of the
// normal-stress formula. z runs from 0 at the surface to π/2 at the bed.
function half(start, x, y) {
  const n = 1024;
  let u = 0, v = 0, product = 0;
  for (let i = 0; i <= n; i++) {
    const z = start + i / n * Math.PI / 4;
    const velocity = ([a, b]) => a * Math.cos(z) + b * Math.cos(3 * z);
    const weight = (i === 0 || i === n ? 1 : i % 2 ? 4 : 2) / (3 * n);
    const a = velocity(x), b = velocity(y);
    u += weight * a;
    v += weight * b;
    product += weight * a * b;
  }
  return { u, v, covariance: product - u * v };
}

Deno.test('the cross stress recovers both within-half covariances with their signs', () => {
  for (
    const [h, x, y] of [
      [1.3, [0.4, 0.8], [-0.3, 0.1]],
      [0.7, [0.4, 0.8], [0.4, 0.8]],
      [1.1, [0, -1], [1, 0]],
    ]
  ) {
    const upper = half(0, x, y), lower = half(Math.PI / 4, x, y);
    const mx = h * (upper.u + lower.u) / 2, my = h * (upper.v + lower.v) / 2;
    const sx = h * (upper.u - lower.u) / 2, sy = h * (upper.v - lower.v) / 2;
    const { mean, contrast } = covariance(h, mx, my, sx, sy);
    near(mean + contrast, h * upper.covariance);
    near(mean - contrast, h * lower.covariance);
    const mirror = covariance(h, -mx, my, -sx, sy);
    near(mean + mirror.mean, 0);
    near(contrast + mirror.contrast, 0);
    const swapped = covariance(h, my, mx, sy, sx);
    near(mean, swapped.mean);
    near(contrast, swapped.contrast);
  }
});

// Even equal half means need not define a flat fitted profile.
// Start with zero contrasts so the first exchange is idle. Compare
// only the added stress, before any column mixing.
const dt = DT / 4, mx = 0.35, my = 0.45;
function pulse(Water, k) {
  const pool = new Water(Infinity, dt);
  pool.h.fill(1);
  pool.mx[k] = mx;
  pool.my[k] = my;
  let state;
  pool.step({
    afterTransport(p, elapsed) {
      assert.equal(elapsed, dt);
      state = { h: p.h.slice(), mx: p.mx.slice(), my: p.my.slice(), sx: p.sx.slice(), sy: p.sy.slice() };
    },
  });
  return state;
}

Deno.test('each internal face shares one transverse correction and a mirror carries none', () => {
  const stress = covariance(1, mx, my, 0, 0);
  const mean = stress.mean * dt / (2 * DX), split = stress.contrast * dt / (2 * DX);
  assert.ok(mean > 0 && split < 0);
  for (const wall of [false, true]) {
    const k = NX * (NY / 2) + (wall ? 0 : NX / 2);
    const fitted = pulse(FittedPool, k), base = pulse(JointPool, k);
    assert.deepEqual(fitted.h, base.h);
    let x = 0, y = 0, angular = 0;
    for (let i = 0; i < NX * NY; i++) {
      const dx = fitted.mx[i] - base.mx[i], dy = fitted.my[i] - base.my[i];
      const vertical = i === k + NX ? 1 : i === k - NX ? -1 : 0;
      const horizontal = i === k + 1 ? 1 : i === (wall ? k : k - 1) ? -1 : 0;
      near(dx, vertical * mean);
      near(dy, horizontal * mean);
      near(fitted.sx[i] - base.sx[i], vertical * split);
      near(fitted.sy[i] - base.sy[i], horizontal * split);
      x += dx;
      y += dy;
      angular += (i % NX - k % NX) * dy - (Math.floor(i / NX) - Math.floor(k / NX)) * dx;
    }
    near(x, 0);
    near(y, 0);
    // In cell units the interior pairs contribute +2 and −2.
    // At the left mirror one positive contribution is absent.
    near(angular, wall ? -mean : 0);
  }
});
