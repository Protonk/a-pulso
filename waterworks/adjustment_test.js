import assert from 'node:assert/strict';
import { adjustment } from './adjustment.js';
import { CornerPool, FittedPool, JointPool } from './joint.js';
import { wall } from './wall.js';

function ordinary(profile, Water) {
  const result = adjustment(profile, Water);
  assert.equal(result.ticks * result.dt, 1 / 12);
  // The edge and fixed probes coincide only on the ordinary grid.
  assert.equal(result.edgeRate, result.fixedRate);
  assert.equal(result.edgeShear, result.fixedShear);
  assert.ok(result.error < 1e-11);
  return result;
}

Deno.test('the first reflected shear impulse subsides while pressure turns the pool', () => {
  const joint = ordinary('shear', JointPool), fitted = ordinary('shear', FittedPool);
  assert.equal(joint.firstRate, wall('shear').edgeShearRate);
  const corner = ordinary('shear', CornerPool);
  for (const result of [joint, fitted, corner]) {
    assert.ok(result.firstRate < -25);
    assert.ok(result.edgeRate > -0.37 && result.edgeRate < -0.35);
    assert.ok(result.edgeShear > 0.049 && result.edgeShear < 0.050);
    assert.ok(result.edgeForce > 4.99 && result.edgeForce < 5);
    assert.ok(result.finalWall > 0.17);
    assert.ok(result.impulse.donor < 0);
    assert.ok(result.impulse.pressure > result.change && result.change > 0);
  }
  // The isolated fitted contribution and the difference between the
  // two evolved pools have opposite signs.
  assert.equal(joint.impulse.covariance, 0);
  assert.ok(fitted.impulse.covariance < -0.00026);
  assert.ok(fitted.change > joint.change);
  assert.equal(corner.impulse.covariance, 0);
  assert.ok(corner.change > fitted.change);
  assert.ok(corner.impulse.pressure < fitted.impulse.pressure);
});

Deno.test('bilinear pressure still dominates the angular change after mixing', () => {
  const joint = ordinary('pressure', JointPool), fitted = ordinary('pressure', FittedPool);
  const corner = ordinary('pressure', CornerPool);
  for (const { firstRate, finalWall, impulse, change } of [joint, fitted, corner]) {
    assert.equal(firstRate, 0);
    assert.ok(finalWall < -8.5 && finalWall > -8.6);
    assert.ok(impulse.pressure < -0.76 && impulse.mix > 0.007);
    assert.ok(Math.abs(impulse.donor) + Math.abs(impulse.covariance) < 1e-6);
    assert.ok(change > -0.752 && change < -0.751);
  }
  assert.ok(Math.abs(fitted.change - joint.change) < 1e-9);
});
