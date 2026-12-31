import assert from 'node:assert/strict';
import { DX, NX } from '../../site/freeboard/fluid.js';
import { crossings, fold } from '../addresses.js';
import { count, direct, emit, exhaustive, masks, pack, range, unpack } from './fold.js';

const kernels = [exhaustive, range, masks, direct];

function compare(points, expected = crossings(points)) {
  const line = pack(points), original = line?.slice() ?? null;
  for (const kernel of kernels) {
    const records = kernel(line);
    assert.deepStrictEqual(unpack(records), expected, kernel.name);
    assert.deepStrictEqual(line, original, kernel.name);
  }
}

function check(xs) {
  compare(xs.map((x) => ({ x })));
}

// Interior cuts are positive. Neighbours can differ in spacing across
// a power of two, and division by DX can erase the distinction.
function neighbours(cut) {
  const value = Float64Array.of(cut), bits = new BigUint64Array(value.buffer);
  bits[0]--;
  const below = value[0];
  bits[0] += 2n;
  return [below, cut, value[0]];
}

Deno.test('four signed integers per event, ordered by face then launch', () => {
  const line = pack([0, DX, 2 * DX, 3 * DX, 1.5 * DX, 0].map((x) => ({ x })));
  assert.ok(line instanceof Float64Array);
  const records = Int32Array.of(1, 0, 2, 1, 1, 4, 5, -1, 2, 1, 3, 1, 2, 3, 4, -1);
  for (const kernel of kernels) {
    assert.deepStrictEqual(kernel(line), records);
  }
});

Deno.test('loss overrides intact crossings and invalid coordinates elsewhere', () => {
  check([]);
  check([DX]);
  check([-0, 0, Number.MIN_VALUE, DX, DX, DX]);
  compare([{ x: 0 }, { x: 10 }, null, { x: 0 }]);
  for (const x of [NaN, Infinity, -Infinity, '1']) {
    compare([{ x }, null]);
    assert.throws(() => pack([{ x }]), RangeError);
  }
});

Deno.test('nearest floats, return touches and neutral runs on every cut', () => {
  for (let face = 1; face < NX; face++) {
    const [l, c, r] = neighbours(face * DX);
    check([c, c, l, l, c, c, l, c, c, r, r, c, l, r, c, r, c, c]);
  }
  const c = 32 * DX;
  check([-1, c, c, ...Array(65536).fill(c), NX * DX, c, c, -1]);
});

Deno.test('direct offsets include both endpoints of the grid and each neutral departure', () => {
  const [left, a, right] = neighbours(96 * DX);
  const [low, b, high] = neighbours(97 * DX);
  // right and low are distinct strict samples in one interval. Only
  // the later launch is the neighbour of the following neutral run.
  const xs = [a, a, left, a, a, right, low, b, b, high, b, low, right, a, a, left, 10, 0];
  const points = xs.map((x) => ({ x })), expected = crossings(points);
  const line = pack(points), plan = count(line);
  const offsets = new Uint32Array(NX);
  for (const { face } of expected) {
    offsets[face]++;
  }
  for (let i = 1; i < NX; i++) {
    offsets[i] += offsets[i - 1];
  }
  assert.deepStrictEqual(plan.offsets, offsets);
  assert.equal(plan.total, expected.length);
  const records = emit(plan);
  assert.deepStrictEqual(unpack(records), expected);
  line.fill(a);
  records.fill(-1);
  assert.deepStrictEqual(unpack(emit(plan)), expected);
  assert.deepStrictEqual(plan.offsets, offsets);
});

Deno.test('one crowded cut advances the final address of a later cut past 16 bits', () => {
  const [left, , right] = neighbours(DX);
  const xs = Array.from({ length: 65538 }, (_, i) => i % 2 ? left : right);
  xs.push(NX * DX);
  const points = xs.map((x) => ({ x })), plan = count(pack(points));
  assert.equal(plan.offsets[1], 65538);
  assert.deepStrictEqual(unpack(emit(plan)), crossings(points));
});

Deno.test('jumps across mask word boundaries and the unused final bit', () => {
  const xs = [];
  for (const face of [1, 32, 65, 64, 160, 191, 128, 96, 33, 1]) {
    const cut = face * DX;
    xs.push(cut, cut, cut);
  }
  check([-Number.MAX_VALUE, ...xs, Number.MAX_VALUE, ...xs.toReversed()]);
  check(Array.from({ length: 513 }, (_, i) => i % 2 ? 0 : NX * DX));
});

Deno.test('seeded mixtures of exact landings, repeated samples and arbitrary jumps', () => {
  let seed = 0x93bc7401;
  function random() {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return seed / 2 ** 32;
  }
  for (let trial = 0; trial < 24; trial++) {
    const xs = [];
    for (let i = 0; i < 40; i++) {
      const face = 1 + Math.floor(random() * (NX - 1));
      const [l, cut, r] = neighbours(face * DX);
      const x = [l, cut, cut, r, random() * 12 - 1, xs.at(-1) ?? cut][Math.floor(random() * 6)];
      for (let count = 1 + Math.floor(random() * 5); count > 0; count--) {
        xs.push(x);
      }
    }
    check(xs);
  }
});

Deno.test('the two transported lines reproduce every addressed crossing', () => {
  for (const detached of [false, true]) {
    const { points, events } = fold(detached);
    compare(points, events);
  }
});
