import assert from 'node:assert/strict';
import { Pool } from '../site/freeboard/fluid.js';
import { CornerPool, FittedPool, JointPool, JointSlabs } from './joint.js';
import { rotation } from './rotation.js';

const near = (x, y, tolerance = 1e-12) => assert.ok(Math.abs(x - y) < tolerance, `${x} vs ${y}`);

// In the core e = ±cos(2θ)dt along the two axes. Each sends a
// fraction a of its thick half. The first step starts with y (down).
// This recurrence neglects dye reaching the taper around the core.
function separate(degrees, hz) {
  const rate = Math.cos(degrees * Math.PI / 90);
  const a = rate / (hz + rate);
  let lower = 0;
  for (let t = 0; t < hz / 4; t++) {
    lower = (1 - a) ** 2 * lower + a * (t % 2 ? 1 : 1 - a);
  }
  return lower;
}

Deno.test('a divergence-free prescription transfers dye only when split by axis', () => {
  for (const method of ['donor', 'linear']) {
    const settings = { prescribed: true, method, hz: 240 };
    for (const degrees of [0, 22.5, 45]) {
      const split = rotation(degrees, settings);
      const joint = rotation(degrees, { ...settings, Water: JointPool });
      near(joint.lower, 0);
      near(split.lower, separate(degrees, settings.hz), 1e-7);
    }
  }
});

Deno.test('shorter split steps approach a nonzero lower fraction even for steady strain', () => {
  const limit = (1 - Math.exp(-0.5)) / 2;
  let previous = 0;
  for (const hz of [120, 240, 480]) {
    const { lower } = rotation(0, { prescribed: true, hz });
    near(lower, separate(0, hz), 1e-9);
    assert.ok(previous < lower && lower < limit);
    previous = lower;
  }
  near(previous, limit, 0.0002);
});

Deno.test('the inward force agrees with the selected vertical profile at every tested angle', () => {
  // In the core v = A r, tr A = 0, A² = I. Div(v ⊗ v) = r.
  // The normal part alone projects onto 2 cos²(2θ) r. The rest
  // must come from the transverse flux. Both profile integrals
  // below are for a unit half difference and zero depth mean.
  const mean = 5 * Math.PI ** 2 / 32, contrast = Math.PI / 8;
  for (const degrees of [0, 22.5, 45]) {
    const normal = 2 * Math.cos(degrees * Math.PI / 90) ** 2;
    const first = (Water) => rotation(degrees, { Water, hz: 240 }).inward;
    const slabs = first(JointSlabs), mixed = first(JointPool), fitted = first(FittedPool);
    near(slabs.mean, 1);
    near(slabs.contrast, 0);
    near(mixed.mean, 1 + normal * (mean - 1));
    near(mixed.contrast, normal * contrast);
    near(fitted.mean, mean);
    near(fitted.contrast, contrast);
    const corner = first(CornerPool);
    near(corner.mean, mean);
    near(corner.contrast, contrast);
  }
});

Deno.test('matching both stress directions reduces angular sensitivity without fixing the amount', () => {
  function pair(Water) {
    const options = { Water, hz: 240 };
    const axis = rotation(0, options), diagonal = rotation(45, options);
    near(axis.before, diagonal.before);
    for (const trial of [axis, diagonal]) {
      assert.equal(trial.steps, 60);
      assert.equal(trial.escaped, 0);
      near(trial.lower, trial.down - trial.up);
      assert.ok(trial.after < trial.before && trial.after > 0);
    }
    return { axis, diagonal, gap: Math.abs(axis.lower - diagonal.lower) };
  }
  const split = pair(Pool), joint = pair(JointPool);
  const slabs = pair(JointSlabs), fitted = pair(FittedPool);
  assert.ok(split.gap > 0.17);
  assert.ok(joint.gap > 0.04 && joint.gap < 0.05);
  assert.ok(slabs.gap < 0.002 && fitted.gap < 0.002);
  assert.ok(fitted.diagonal.lower > 5 * slabs.diagonal.lower);
  assert.ok(Math.abs(fitted.axis.after - fitted.diagonal.after) < 0.005);
});
