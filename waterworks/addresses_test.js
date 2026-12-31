import assert from 'node:assert/strict';
import { DX, mixing, mixingAt, NX, NY } from '../site/freeboard/fluid.js';
import { crossings, fold, release } from './addresses.js';

Deno.test('the hoop changes which launch neighbours straddle cut 180', () => {
  const attached = fold(false), detached = fold(true);
  for (const trial of [attached, detached]) {
    assert.equal(trial.points.length, 513);
    assert.equal(trial.at180, trial.events.filter(({ face }) => face === 180).length);
  }
  assert.equal(attached.events.length, 17);
  assert.equal(detached.events.length, 12);
  assert.deepStrictEqual(attached.events.filter(({ face }) => face === 180), [
    { face: 180, from: 98, to: 99, direction: 1 },
    { face: 180, from: 258, to: 259, direction: -1 },
    { face: 180, from: 344, to: 345, direction: 1 },
  ]);
  assert.deepStrictEqual(detached.events.filter(({ face }) => face === 180), [
    { face: 180, from: 144, to: 145, direction: 1 },
  ]);
});

Deno.test('touches are neutral between the two nearest floats on opposite sides', () => {
  const cut = 180 * DX;
  assert.equal(cut, 9.375);
  const ulp = 8 * Number.EPSILON; // Spacing throughout [8, 16).
  const left = cut - ulp, right = cut + ulp;
  const points = [cut, left, cut, left, cut, cut, right, cut, left, cut].map((x) => ({ x }));
  assert.deepStrictEqual(crossings(points), [
    { face: 180, from: 3, to: 6, direction: 1 },
    { face: 180, from: 6, to: 8, direction: -1 },
  ]);
});

Deno.test('a lost sample invalidates even crossings elsewhere on the strand', () => {
  const left = { x: DX / 2 }, right = { x: 2 * DX };
  assert.equal(crossings([left, right, null, left]), null);
  assert.throws(() => crossings([left, { x: NaN }, right]), RangeError);
});

Deno.test('all 512 zigzag segments cross every interior cut in alternating directions', () => {
  const points = Array.from({ length: 513 }, (_, i) => ({ x: i % 2 === 0 ? 0 : NX * DX }));
  const events = crossings(points);
  assert.equal(events.length, 512 * 191);
  for (const [index, event] of events.entries()) {
    const from = index % 512;
    assert.equal(event.face, 1 + Math.floor(index / 512));
    assert.equal(event.from, from);
    assert.equal(event.to, from + 1);
    assert.equal(event.direction, from % 2 === 0 ? 1 : -1);
  }
});

Deno.test('one-tick and eight-tick blocks recover the same weights at all water addresses', () => {
  const short = release(1), long = release(8);
  for (const trial of [short, long]) {
    assert.equal(trial.sweeps, 16);
    assert.deepStrictEqual(trial.faces, [256, 257, 258]);
  }
  assert.deepStrictEqual(short.weights, long.weights);
  const cells = NX * NY, { weights } = short;
  assert.equal(weights.length, 2 * cells);
  assert.ok(weights.every((w) => 0 <= w && w <= 1));
  assert.equal(weights.subarray(0, cells).filter((w) => w > 0).length, 89);
  assert.equal(weights.subarray(cells).filter((w) => w > 0).length, 88);
});

Deno.test('the worn tile and its reflection have different mixing rates', () => {
  const worn = NX + 17, reflected = NX + (NX - 1 - 17);
  assert.equal(mixingAt(worn), 1.1 * mixing);
  assert.equal(mixingAt(reflected), mixing);
});
