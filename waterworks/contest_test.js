import assert from 'node:assert/strict';
import { isDeepStrictEqual } from 'node:util';
import { DX, firstLane, NX, Pool, rimCell } from '../site/freeboard/fluid.js';
import { trial } from './contest.js';
import { moving } from './experiment.js';
import { JointSlabs } from './joint.js';

// Omit tick 84 and detach the rotor. Tick 85 must still rejoin the
// scheduled stroke. At 120 Hz the ordinary built-in hand is a control.
for (const Water of [Pool, JointSlabs]) {
  Deno.test(Water.name + ' at 120 Hz matches moving after skipping and detaching', () => {
    const edits = { skip: true, detach: true }, ticks = 86;
    const disk = { x: 9.82, y: 3.20, radius: 0.06 };
    const expected = moving({ Water, end: ticks, disk, ...edits });
    const { pool, dye, summary } = trial(Water, { ticks, subdivisions: 1, ...edits });
    for (const key of ['h', 'mx', 'my', 'sx', 'sy', 'boundary']) {
      assert.ok(isDeepStrictEqual(pool[key], expected.pool[key]), key);
    }
    assert.equal(pool.escaped, expected.pool.escaped);
    assert.ok(isDeepStrictEqual(dye, expected.dye), 'dye');
    assert.equal(summary.escaped, expected.escaped);
    assert.equal(summary.handWork, expected.pool.hand.work);
    assert.equal(summary.hoopWork, expected.hoop.waterWork);
    assert.equal(summary.omega, expected.hoop.omega);
  });
}

Deno.test('choose one dose per contest', () => {
  assert.throws(() => trial(Pool, { ticks: 0, rimDose: true, nearDose: true }), RangeError);
});

for (const [side, face, dose] of [[1, 259, 'rimDose'], [2, 460, 'nearDose']]) {
  Deno.test(`the dose by face ${face} precedes contact 72 and leaves both edits at 84`, () => {
    const options = { [dose]: true, skip: true, detach: true, subdivisions: 1 };
    const before = trial(Pool, { ...options, ticks: 72 });
    assert.ok(before.dye.every((mg) => mg === 0));
    const k = rimCell(side, face - firstLane(side));
    const disk = { x: (k % NX + 0.5) * DX, y: (Math.floor(k / NX) + 0.5) * DX, radius: 0.01, tick: 72 };
    const expected = moving({ disk, end: 86, skip: true, detach: true });
    const { dye, summary } = trial(Pool, { ...options, ticks: 86 });
    assert.ok(isDeepStrictEqual(dye, expected.dye), 'dye');
    assert.equal(summary.handWork, expected.pool.hand.work);
    assert.equal(summary.hoopWork, expected.hoop.waterWork);
  });
}

Deno.test('the rim dose changes recovered dye while the live JointSlabs water stays identical', () => {
  const a = trial(JointSlabs), b = trial(JointSlabs, { rimDose: true });
  for (const key of ['h', 'mx', 'my', 'sx', 'sy', 'boundary', 'escaped']) {
    assert.ok(isDeepStrictEqual(a.pool[key], b.pool[key]), key);
  }
  for (const key of ['faces', 'volumes']) {
    assert.ok(isDeepStrictEqual(a[key], b[key]), key);
  }
  for (const key of ['steps', 'first', 'minimum', 'handWork', 'hoopWork', 'omega']) {
    assert.equal(a.summary[key], b.summary[key], key);
  }
  assert.ok(a.summary.escaped < 1e-30 && b.summary.escaped > 1e-6); // mg, at 240 Hz
});
