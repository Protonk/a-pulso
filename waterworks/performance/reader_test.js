import assert from 'node:assert/strict';
import { DX, NX, NY } from '../../site/freeboard/fluid.js';
import { reverse } from '../source.js';
import { firstSpill } from './history.js';
import { captureHistory, captureReader, prepareReader } from './reader.js';
import { control } from './reader_control.js';
import { prepareSeries } from './series.js';

const cells = NX * NY, size = 2 * cells;

function sweep() {
  return { face: new Float64Array(size), exchange: new Float64Array(cells), stride: 1 };
}

function release(loss, selected = false) {
  const lost = loss * (DX * DX) / 2;
  return { exits: [{ cell: 0, depth: 1, lost, selected: selected ? lost : 0 }] };
}

function select(history, cell) {
  const exits = history.at(-1).exits.map((e) => e.cell === cell ? e : { ...e, selected: 0 });
  return [...history.slice(0, -1), { exits }];
}

function reference(history) {
  return reverse(new Float64Array(size), history);
}

function sameBits(weights, expected) {
  assert.deepStrictEqual(new BigUint64Array(weights.buffer), new BigUint64Array(expected.buffer));
}

Deno.test('first spill, all three outlets together and each one separately', () => {
  const records = captureHistory(), stored = prepareReader(records), fresh = captureReader();
  assert.deepStrictEqual(records, firstSpill());
  const trial = prepareSeries(records);
  assert.deepStrictEqual(fresh.outlets, [12479, 12671, 12863]);
  for (const cell of [undefined, ...fresh.outlets]) {
    const original = cell === undefined ? trial : trial.atCell(cell);
    const h = cell === undefined ? records : select(records, cell);
    const weights = reference(h);
    const fields = original.masked(), masks = BigUint64Array.from(original.support(), BigInt);
    assert.deepStrictEqual(masks, control(h));
    for (const reader of [fresh, stored]) {
      assert.equal(reader.sweeps, 16);
      assert.equal(reader.discharges, 1);
      assert.equal(reader.degree, 16);
      sameBits(reader.reverse(cell), weights);
      assert.deepStrictEqual(reader.masked(cell), fields);
      assert.deepStrictEqual(reader.support(cell), masks);
    }
  }
});

Deno.test('at 0.7 s all six prior discharges affect the final reading', () => {
  const records = captureHistory(84), stored = prepareReader(records), fresh = captureReader(84);
  assert.equal(stored.sweeps, 28);
  assert.equal(stored.discharges, 7);
  assert.equal(stored.degree, 34);
  assert.equal(stored.outlets.length, 13);
  for (const cell of [undefined, 13055]) {
    const h = cell === undefined ? records : select(records, cell);
    const weights = reference(h), masks = control(h);
    const fields = stored.masked(cell);
    assert.deepStrictEqual(fresh.masked(cell), fields);
    for (const reader of [fresh, stored]) {
      sameBits(reader.reverse(cell), weights);
      assert.deepStrictEqual(reader.support(cell), masks);
    }
    assert.equal(fields.length, 35);
    for (let i = 0; i < size; i++) {
      let total = 0, observed = 0n;
      for (let j = 0; j < fields.length; j++) {
        const x = fields[j][i];
        if (x !== 0) {
          assert.ok(x > 0);
          observed |= 1n << BigInt(j);
          total += x;
        }
      }
      assert.equal(observed, masks[i]);
      assert.ok(Math.abs(total - weights[i]) <= 32 * Number.EPSILON * weights[i]);
    }
  }
  const all = stored.reverse();
  assert.equal(all.filter((x) => x !== 0).length, 1151);
  for (let k = 0; k < records.length - 1; k++) {
    if (records[k].exits) {
      const omitted = reference(records.toSpliced(k, 1));
      assert.ok(omitted.some((x, i) => x !== all[i]));
    }
  }
  const skipped = reference(records.filter((s, i) => !s.exits || i === records.length - 1));
  assert.ok(Math.abs(skipped[13247] - all[13247]) > 2.6e-6);
});

Deno.test('each refill reads the old upper weight and shifts only the amount moving up', () => {
  const end = release(1, true);
  const reader = prepareReader([release(0.25), release(0.5), end]);
  const fields = reader.masked();
  assert.equal(fields[0][0], 3 / 8);
  assert.equal(fields[1][cells], 9 / 32);
  assert.equal(reader.reverse()[cells], 9 / 32);
  const emptied = prepareReader([release(1), end]);
  assert.equal(emptied.support()[0], 0n);
  assert.equal(emptied.support()[cells], 2n);
  assert.equal(emptied.masked()[1][cells], 0.5);
});

Deno.test('bit 63 survives alternating refills and sweeps, including underflow', () => {
  const step = sweep();
  const stages = Array.from({ length: 63 }, (_, i) => i % 2 ? step : release(0.5));
  const end = release(1, true);
  for (const rate of [0.25, 2 ** -40]) {
    step.exchange[0] = rate;
    const records = [...stages, end], reader = prepareReader(records);
    const bits = reader.support();
    assert.equal(bits[0], 0x5555555555555555n);
    assert.equal(bits[cells], 0xAAAAAAAAAAAAAAAAn);
    assert.equal(reader.masked()[63][cells], rate === 0.25 ? 2 ** -126 : 0);
    sameBits(reader.reverse(), reference(records));
  }
  assert.throws(() => prepareReader([...stages, step, end]), /63/);
});

Deno.test('checked inputs and outputs cannot change a later query', () => {
  const step = sweep(), end = release(0.5, true), previous = release(0.5);
  step.face[0] = -0.25;
  step.exchange[0] = -0.25;
  // A view can expose an alias when a caller controls its slice method.
  step.face.slice = () => step.face;
  step.exchange.slice = () => step.exchange;
  const history = [step, previous, end];
  const expected = reference(history), run = prepareReader(history);
  const fields = run.masked(), masks = run.support();
  step.face.fill(0);
  step.exchange.fill(0);
  previous.exits[0].lost = 0;
  end.exits[0].selected = 0;
  history.length = 0;
  run.reverse().fill(0);
  run.support().fill(0n);
  run.masked()[0].fill(0);
  assert.throws(() => run.outlets.push(1), TypeError);
  sameBits(run.reverse(), expected);
  assert.deepStrictEqual(run.support(), masks);
  assert.deepStrictEqual(run.masked(), fields);
});

Deno.test('reject invalid records and distinguish earlier selections from terminal queries', () => {
  const end = release(1, true), invalid = sweep();
  invalid.exchange[0] = 0.6;
  assert.throws(() => prepareReader([invalid, end]), /equalization/);
  assert.throws(() => prepareReader([end, end]), /final/);
  assert.throws(() => prepareReader([sweep()]), /discharge/);
  assert.throws(() => prepareReader([release(2), end]), /Invalid/);
  assert.throws(() => prepareReader([end]).reverse(1), /selected/);
  assert.throws(() => captureReader(77));
});
