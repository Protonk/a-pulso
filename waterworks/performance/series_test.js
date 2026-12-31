import assert from 'node:assert/strict';
import { DX, NX, NY } from '../../site/freeboard/fluid.js';
import { release } from '../addresses.js';
import { reverse } from '../source.js';
import { firstSpill } from './history.js';
import { prepareSeries } from './series.js';

const cells = NX * NY, size = 2 * cells;

function sweep(stride = 1) {
  return { face: new Float64Array(size), exchange: new Float64Array(cells), stride };
}

function exit(cell, fraction = 1) {
  const lost = DX * DX / 2;
  return { cell, depth: 1, lost, selected: fraction * lost };
}

function check(history) {
  const trial = prepareSeries(history);
  const reference = reverse(new Float64Array(size), history);
  const scalar = trial.reverse();
  assert.deepStrictEqual(new BigUint64Array(scalar.buffer), new BigUint64Array(reference.buffer));
  const fields = trial.sparse(), masks = trial.support();
  assert.deepStrictEqual(fields, trial.dense());
  assert.equal(fields.length, history.length);
  const counts = fields.map(() => 0);
  for (let i = 0; i < size; i++) {
    let observed = 0;
    for (let j = 0; j < fields.length; j++) {
      const value = fields[j][i];
      assert.ok(value >= 0 && value <= 1);
      if (value > 0) {
        observed |= 1 << j;
        counts[j]++;
      }
    }
    assert.equal(observed, masks[i]);
    assert.equal(observed & (i < cells ? 0xAAAA : 0x15555), 0);
  }
  return { fields, scalar, counts, masks };
}

Deno.test('fixed first spill ends at twelve switches and recovers the full response at z = 1', () => {
  const { fields, counts, scalar } = check(firstSpill());
  assert.deepStrictEqual(counts, [89, 88, 89, 84, 85, 80, 81, 76, 74, 55, 52, 35, 8, 0, 0, 0, 0]);
  const { weights } = release(8);
  assert.deepStrictEqual(scalar, weights);
  for (let i = 0; i < size; i++) {
    const total = fields.reduce((sum, field) => sum + field[i], 0);
    // Regression tolerance for this capture only. No absolute floor
    // even at the smallest positive addresses. Zeros must agree.
    assert.ok(Math.abs(total - weights[i]) <= 32 * Number.EPSILON * weights[i]);
  }
});

Deno.test('negative faces travel backwards across the row and column before equalization', () => {
  const first = sweep(), second = sweep(NX);
  first.face[0] = -0.25;
  first.exchange[0] = 0.25;
  second.face[cells] = -0.5;
  second.exchange[0] = -0.25;
  const { fields, counts } = check([first, second, { exits: [exit(0), exit(3, 0)] }]);
  assert.deepStrictEqual(counts, [2, 2, 2]);
  assert.deepStrictEqual(fields.map((field) => field[0]), [0.75, 0, 1 / 16]);
  assert.deepStrictEqual(fields.map((field) => field[1]), [3 / 16, 0, 1 / 64]);
  assert.equal(fields[1][cells], 1 / 4);
  assert.equal(fields[1][cells + NX], 1 / 8);
});

function alternating(rate) {
  const steps = Array.from({ length: 16 }, (_, j) => {
    const step = sweep();
    step.exchange[0] = j % 2 === 0 ? rate : -rate;
    return step;
  });
  return [...steps, { exits: [exit(0)] }];
}

Deno.test('all 16 switches are possible, even with a subnormal path weight', () => {
  const { fields, masks } = check(alternating(2 ** -67));
  assert.equal(fields[16][0], 2 ** -1072);
  assert.equal(masks[0], 0x15555);
  assert.equal(masks[cells], 0xAAAA);
  // The reachability calculation must remain independent of arithmetic
  // underflow. The same path exists after its numerical weight vanishes.
  const tiny = prepareSeries(alternating(2 ** -68));
  assert.equal(tiny.sparse()[16][0], 0);
  assert.equal(tiny.support()[0], masks[0]);
});

Deno.test('exact support differs from a subtraction residue in either direction', () => {
  const spent = sweep();
  spent.face[0] = -0.75;
  spent.face[1] = 0.25;
  const full = check([spent, { exits: [exit(1, 0.1)] }]);
  assert.equal(full.masks[1], 0);
  assert.equal(full.scalar[1], -(2 ** -57));
  const almost = sweep();
  almost.face[0] = -(0.25 - 2 ** -55);
  almost.face[1] = 0.75;
  const left = check([almost, { exits: [exit(1)] }]);
  assert.equal(left.fields[0][1], 2 ** -55);
  assert.equal(left.masks[1], 1);
  assert.equal(left.scalar[1], 0);
});

Deno.test('a prepared history owns the fractions and no call inherits old weights', () => {
  const step = sweep(), end = exit(1, 0.5);
  step.face[0] = 0.25;
  const run = prepareSeries([step, { exits: [end] }]);
  step.face[0] = -1;
  end.selected = 0;
  run.reverse().fill(0);
  run.sparse()[0].fill(0);
  assert.equal(run.reverse()[0], 0.125);
  assert.equal(run.sparse()[0][0], 0.125);
});

Deno.test('reject extra releases, excess orders, broken walls and overspent donors', () => {
  const spill = { exits: [exit(0)] }, step = sweep();
  for (
    const history of [
      [],
      [step],
      [spill, spill],
      [step, spill, step],
      [step, { exits: [] }],
      [step, { exits: [exit(0), exit(0)] }],
      [step, { exits: [exit(0, 1.1)] }],
      [step, { exits: [exit(NX + 1)] }],
      [...Array(17).fill(step), spill],
      [sweep(2), spill],
      [{ ...step, face: new Float64Array(cells) }, spill],
    ]
  ) {
    assert.throws(() => prepareSeries(history));
  }
  step.face[NX - 1] = 0.01;
  assert.throws(() => prepareSeries([step, spill]), /horizontal/);
  step.face[NX - 1] = 0;
  step.exchange[0] = NaN;
  assert.throws(() => prepareSeries([step, spill]), /equalization/);
  step.exchange[0] = 0;
  step.face[0] = -(0.25 + 2 ** -54);
  step.face[1] = 0.75;
  assert.throws(() => prepareSeries([step, spill]), /horizontal/);
});
