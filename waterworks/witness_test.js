import assert from 'node:assert/strict';
import { test } from 'node:test';
import { REST } from '../site/freeboard/dimensions.js';
import { DT, DX, mixing, NX, NY, Pool } from '../site/freeboard/fluid.js';
import { fastMean, slowMean, tilt } from '../site/motion.js';
import { moving } from './experiment.js';
import { hoopTrial } from './compare.js';
import { JointPool } from './joint.js';
import { witness } from './witness.js';

function near(x, y, tolerance = 1e-12) {
  assert.ok(Number.isFinite(x) && Number.isFinite(y) && Math.abs(x - y) < tolerance, `${x} vs ${y}`);
}

test('two cosines translate the sets in opposite directions on both water clocks', () => {
  // The first and third amplitudes are +1 and −2 m/s. Uniform near the
  // witnesses throughout the step, they decay at rates 1 and 9 on the
  // local clock. Compute the two displacements directly from the modes.
  const first = 2 / Math.PI, third = -4 / (3 * Math.PI);
  const t = mixing * DT / (REST * REST), slow = slowMean(t), fast = fastMean(t);
  for (const Water of [Pool, JointPool]) {
    const pool = new Water(), w = witness();
    const initial = w.read();
    assert.deepEqual(initial.surface, initial.upper);
    near(initial.surface.line.length, 0.12);
    near(initial.surface.rim.length, 128 * 0.12 * Math.sin(Math.PI / 128));
    assert.equal(initial.surface.line.crossings, 1);
    assert.equal(initial.surface.rim.crossings, 2);
    pool.mx.fill((first - third) * REST);
    pool.sx.fill((tilt * first + (Math.SQRT2 + 1) * third) * REST);
    pool.step(w);
    const { surface, upper } = w.read();
    near(surface.patch.dx, DT * (slow - 2 * fast));
    near(upper.patch.dx, Math.SQRT2 * DT * (first * slow + third * fast));
    assert.ok(surface.patch.dx < 0 && upper.patch.dx > 0);
    for (const group of [surface, upper]) {
      near(group.patch.rms, initial.surface.patch.rms);
      near(group.line.length, initial.surface.line.length);
      near(group.rim.length, initial.surface.rim.length);
    }
  }
});

test('interior samples see three crossings where the two endpoints suggest one', () => {
  const pool = new Pool();
  for (let j = 0; j < NY; j++) {
    pool.mx.fill(j % 6 < 3 ? 1 : -1, j * NX, (j + 1) * NX);
  }
  const w = witness({ x: 96 * DX, y: 48 * DX, diameter: 'y', radius: 5 * DX });
  assert.equal(w.read().surface.line.crossings, 0);
  pool.step(w);
  const { surface, upper } = w.read();
  for (const group of [surface, upper]) {
    assert.equal(group.line.crossings, 3);
    assert.ok(group.line.length > 10 * DX);
  }
});

test('losing a drifter at a sealed wall breaks the sampled curve without reporting a spill', () => {
  const pool = new Pool(Infinity);
  const w = witness({ x: 9.999, y: 2.5, radius: 0.0005 });
  pool.mx.fill(REST);
  pool.step(w);
  const { surface, upper } = w.read();
  assert.equal(pool.escaped, 0);
  assert.ok(surface.patch.count > 0 && surface.patch.lost > 0);
  assert.equal(surface.patch.count + surface.patch.lost, 1804);
  assert.equal(surface.rim.length, null);
  assert.equal(surface.line.crossings, null);
  assert.equal(upper.patch.count, 0);
  assert.equal(upper.patch.dx, null);
  const sample = w.positions();
  assert.equal(sample.surface.patch.filter(Boolean).length, surface.patch.count);
  assert.ok(sample.upper.line.every((p) => p === null));
  sample.surface.patch.find(Boolean).x = -1;
  assert.ok(w.positions().surface.patch.find(Boolean).x > 0);
});

test('count clipped starts separately, and keep exited dye out of the centroid', () => {
  const w = witness({ x: 0, y: 2.5, line: 1 });
  const dye = new Float64Array(2 * NX * NY);
  dye[0] = 0.25;
  dye[NX * NY + 1] = 0.125;
  const { surface, bottle } = w.read(dye, 0.125);
  assert.equal(surface.patch.clipped, 902);
  assert.equal(surface.patch.lost, 0);
  assert.equal(surface.rim.length, null);
  near(bottle.mass, 0.375);
  near(bottle.right, 0.125);
  near(bottle.dx, 5 * DX / 6);
  near(bottle.escaped, 0.125);
  dye[0] = -1;
  assert.throws(() => w.read(dye), RangeError);
  assert.throws(() => witness({ radius: 0 }), RangeError);
  assert.throws(() => witness({ line: NX }), RangeError);
  assert.throws(() => witness({ samples: 3 }), RangeError);
});

test('a majority of the surface samples and a majority of the dye finish on opposite sides', () => {
  // All three start on a disk straddling face 166. Compare two point
  // resolutions on exactly the same water, down to the accepted step.
  const coarse = witness(), fine = witness({ side: 96, samples: 256 });
  const { checks } = moving({
    witness: {
      afterSpill(pool, dt) {
        coarse.afterSpill(pool, dt);
        fine.afterSpill(pool, dt);
      },
      read: coarse.read,
    },
  });
  const [start, middle, end] = checks;
  assert.deepEqual(checks.map((r) => r.tick), [84, 114, 180]);
  near(start.bottle.right, 0.5);
  assert.equal(start.surface.patch.right, 902);
  assert.equal(start.upper.patch.right, 902);
  assert.ok(middle.surface.patch.right > 902 && middle.upper.patch.right > 902);
  assert.ok(middle.bottle.right > 0.5);

  const { surface, upper, bottle } = end;
  assert.equal(surface.patch.count, 1804);
  assert.equal(upper.patch.count, 1804);
  near(surface.patch.dx, 0.0576, 0.0001);
  near(upper.patch.dx, -0.0713, 0.0001);
  assert.ok(surface.patch.right > 902 && upper.patch.right < 902);
  near(bottle.mass, 1);
  near(bottle.right, 0.312676, 0.000001);
  near(bottle.upper.mass, 0.890273, 0.000001);
  near(bottle.lower.mass, end.totals.lower);
  near(bottle.upper.dx, -0.0694, 0.0001);
  assert.equal(bottle.escaped, 0);
  // The horizontal diameter shortens even as the perimeter doubles.
  assert.ok(surface.line.length < start.surface.line.length / 2);
  assert.ok(surface.rim.length > 2 * start.surface.rim.length);
  const refined = fine.read();
  for (const key of ['surface', 'upper']) {
    const a = end[key], b = refined[key];
    assert.equal(b.patch.count, 7232);
    near(a.patch.right / a.patch.count, b.patch.right / b.patch.count, 0.001);
    near(a.patch.dx, b.patch.dx, 0.0001);
    near(a.line.length, b.line.length, 0.0001);
    near(a.rim.length, b.rim.length, 0.0001);
  }
});

test('moving the launch by one row either way removes the disagreement', () => {
  for (const row of [19, 21]) {
    const disk = { y: (row + 0.5) * DX };
    const { checks } = moving({ disk, witness: witness(disk) });
    const { surface, upper, bottle } = checks.at(-1);
    const right = row === 21;
    for (const { patch } of [surface, upper]) {
      assert.equal(patch.lost, 0);
      assert.equal(patch.right > patch.count / 2, right);
      assert.equal(patch.dx > 0, right);
    }
    near(bottle.mass, 1);
    assert.equal(bottle.right > 0.5, right);
  }
});

test('changing only the tracer leaves the sampled paths fixed on joint water', () => {
  const trial = (method) => moving({ Water: JointPool, method, witness: witness() }).checks.at(-1);
  const donor = trial('donor'), linear = trial('linear');
  assert.deepEqual(donor.surface, linear.surface);
  assert.deepEqual(donor.upper, linear.upper);
  assert.ok(linear.bottle.rms < donor.bottle.rms);
  for (const { surface, upper, bottle } of [donor, linear]) {
    assert.ok(surface.patch.dx > 0 && upper.patch.dx < 0 && bottle.dx < 0);
    near(bottle.mass + bottle.escaped, 1);
  }
});

test('a line folds across the section with the hoop, beside a narrow stretched disk', () => {
  const on = hoopTrial(), off = hoopTrial({ detach: true });
  assert.deepEqual(on.checks[0], off.checks[0]);
  assert.equal(off.hoop.ticks, 24);
  const first = on.checks[0], last = on.checks.at(-1);
  for (const key of ['surfaceLine', 'upperLine']) {
    near(first[key].length, 0.8);
    assert.equal(first[key].crossings, 1);
    assert.equal(last[key].crossings, 3);
    assert.equal(off.checks.at(-1)[key].crossings, 1);
  }
  const { upper, bottle } = last.disk;
  near(first.disk.upper.patch.major, 0.03, 0.0001);
  assert.ok(upper.patch.major > 0.18 && upper.patch.minor < 0.007);
  assert.ok(upper.patch.raster.minor > 2 * upper.patch.minor);
  assert.ok(bottle.upper.minor > upper.patch.raster.minor);
  assert.ok(last.totals.lower > 0.07);
});
