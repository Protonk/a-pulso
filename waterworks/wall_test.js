import assert from 'node:assert/strict';
import { DX, G, NX, NY } from '../site/freeboard/fluid.js';
import { wall } from './wall.js';

const near = (a, b) => assert.ok(Math.abs(a - b) < 1e-11, `${a} vs ${b}`);
const u = 0.35, v = 0.45;
const a = Math.PI / (2 * NX), b = Math.PI / (2 * NY);
const sa = Math.sin(a), sb = Math.sin(b);
// Integrating the two cosine modes squared gives these stress factors
// for unit mean with zero shear and unit shear with zero mean.
const r = (2 - Math.SQRT2) / 4;
const mean = Math.PI ** 2 / 8 * ((1 - r) ** 2 + 9 * r ** 2);
const shear = 5 * Math.PI ** 2 / 32;

Deno.test('smooth slip separates donor error from the smaller fitted strip moment', () => {
  const result = wall('slip');
  // Sum of neighbouring sines averaged onto positive faces times
  // (1 + t cos) at the upstream centre. All velocities are positive.
  function sum(n, angle, t) {
    return Math.cos(angle) * (1 / Math.tan(angle) + t * n * Math.sin(angle) / 2);
  }
  const donor = DX ** 2 * u * v * (sum(NX, a, -0.2) / sb - sum(NY, b, 0.3) / sa);
  // Each line of cell-centred sines sums to the reciprocal of its
  // first sample. Terms odd about the middle cancel in the strip.
  const correction = DX ** 2 * u * v * (mean - 1) * (sb / sa - sa / sb);
  near(result.normal, 0);
  near(result.pressure, 0);
  near(result.donor, donor);
  near(result.covariance, correction);
  near(result.joint - result.reflection, donor);
  near(result.fitted - result.joint, correction);
  assert.ok(result.reflection < donor && donor < 0 && correction > 0);
});

Deno.test('opposite normal layers expose a first-order strip even at zero mean velocity', () => {
  const result = wall('shear');
  const donor = DX ** 2 * u * v * (NX * sb - 1 / sb);
  near(result.wall, 0);
  near(result.joint, donor);
  near(result.fitted, shear * donor);
  near(result.error, 0);
  assert.ok(result.edgeShearRate * DX < -1);
});

Deno.test('pressure and fitted normal stress can each exert torque without any internal defect', () => {
  // Midpoint sums of the squared arm on each pair of opposite walls.
  const x = (NX * DX / 2) ** 2 * (1 - 1 / NY) * (1 - 1 / NX ** 2);
  const y = (NY * DX / 2) ** 2 * (1 - 1 / NX) * (1 - 1 / NY ** 2);
  for (
    const [profile, expected] of [
      ['pressure', 2 * G * 0.08 / 3 * (y - x)],
      ['normal', 4 * shear * u ** 2 * 0.08 / 3 * y],
    ]
  ) {
    const result = wall(profile);
    near(result[profile], expected);
    near(result.wall, expected);
    near(result.donor, 0);
    near(result.covariance, 0);
    near(result.joint, expected);
    near(result.fitted, expected);
  }
});
