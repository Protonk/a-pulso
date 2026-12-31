import assert from 'node:assert/strict';
import { DX, NX, NY } from '../../site/freeboard/fluid.js';
import { reverse } from '../source.js';
import { captureHistory, prepareReader } from './reader.js';
import { control } from './reader_control.js';

const cells = NX * NY, size = 2 * cells, half = DX * DX / 2;

function sweep() {
  return { stride: 1, face: new Float64Array(size), exchange: new Float64Array(cells) };
}

function spill(cell, fraction) {
  return { exits: [{ cell, depth: 1, lost: half, selected: fraction * half }] };
}

function check(records) {
  const reader = prepareReader(records), bits = control(records);
  assert.deepStrictEqual(reader.support(), bits);
  const weights = reader.reverse(), expected = reverse(new Float64Array(size), records);
  assert.deepStrictEqual(new BigUint64Array(weights.buffer), new BigUint64Array(expected.buffer));
  return { bits, weights, fields: reader.masked() };
}

Deno.test('tick 93 reaches order 36 with fifteen earlier discharges', () => {
  const records = captureHistory(93);
  assert.equal(records.filter((s) => s.exits).length, 16);
  const { bits, fields } = check(records);
  assert.equal(fields.length, 62);
  assert.equal(bits.filter((m) => m !== 0n).length, 2284);
  assert.equal(bits.filter((m) => m >> 36n).length, 147);
  assert.ok(bits.every((m) => m >> 37n === 0n));
  const observed = new BigUint64Array(size);
  let count = 0;
  for (const [j, field] of fields.entries()) {
    const bit = 1n << BigInt(j);
    for (let i = 0; i < size; i++) {
      if (field[i] > 0) {
        observed[i] |= bit;
        count++;
      }
    }
  }
  assert.equal(count, 27496);
  assert.deepStrictEqual(observed, bits);
  assert.throws(() => captureHistory(94), /63/);
});

// The upper donor at 0 moves right, changes half, then refills cell 1
// after its entire upper half leaves. A later split at 1 decides whether
// that two-switch route reaches the selected send in the same cell.
Deno.test('a full refill carries a scalar residue or a true path through a split donor', () => {
  const first = sweep(), split = sweep();
  first.face[0] = 1;
  first.exchange[1] = 0.5;
  split.face[0] = -0.75;
  split.face[1] = 0.25;
  const spent = check([first, spill(1, 0), split, spill(1, 0.1)]);
  assert.equal(spent.bits[0], 0n);
  assert.equal(spent.fields[2][0], 0);
  assert.equal(spent.weights[0], -(2 ** -59));
  // A supplied unselected volume can be either signed zero. The
  // negative scalar residue times zero at full loss distinguishes them.
  for (const zero of [0, -0]) {
    const { weights } = check([spill(1, zero), split, spill(1, 0.1)]);
    assert.equal(weights[1], zero);
  }

  // The outgoing sum still rounds to one. The actual wait has weight 2^-55.
  split.face[0] = -(0.25 - 2 ** -55);
  split.face[1] = 0.75;
  const retained = check([first, spill(1, 0), split, spill(1, 1)]);
  assert.equal(retained.bits[0], 4n);
  assert.equal(retained.fields[2][0], 2 ** -57);
  assert.equal(retained.weights[0], 0);

  split.face[0] = -(0.25 + 2 ** -54);
  assert.throws(() => prepareReader([first, spill(1, 0), split, spill(1, 1)]), /horizontal/);
});

Deno.test('reaching cell 63 from lower cell 0 requires every move and every switch', () => {
  const steps = Array.from({ length: 63 }, (_, i) => {
    const s = sweep(), lower = i % 2 === 0;
    s.face[lower ? i + cells : i] = 1;
    s.exchange[i + 1] = lower ? -0.5 : 0.5;
    return s;
  });
  const records = [...steps, spill(63, 1)];
  const { bits, fields } = check(records);
  assert.equal(bits[cells], 1n << 63n);
  assert.equal(fields[63][cells], 2 ** -63);
  assert.equal(bits[0], 0n);
  assert.throws(() => control([steps[0], ...records]), /63/);
});

Deno.test('a prior positive withdrawal can be too small to represent its refill ratio', () => {
  const prior = { exits: [{ cell: 0, depth: 1e6, lost: Number.MIN_VALUE, selected: 0 }] };
  const { bits, fields } = check([prior, spill(0, 1)]);
  assert.equal(bits[cells], 2n);
  assert.equal(fields[1][cells], 0);
});
