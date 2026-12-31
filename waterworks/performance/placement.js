// Sweep crossing density without changing the number of launches.
// Every adjacent pair is distinct even when both lie between the same cuts.
import assert from 'node:assert/strict';
import { DX, NX } from '../../site/freeboard/fluid.js';
import { crossings } from '../addresses.js';
import { lines } from './fixtures.js';
import { count, direct, emit, exhaustive, pack, range, unpack } from './fold.js';
import { group } from './time.js';

function* spans() {
  for (const jumps of [0, 1, 2, 4, 8, 16, 32, 64, 128, 192, 256, 384]) {
    const points = Array.from({ length: 513 }, (_, i) => {
      const margin = i % 2 ? DX / 4 : DX / 2;
      return { x: Math.floor(i * jumps / 512) % 2 ? NX * DX - margin : margin };
    });
    const events = crossings(points);
    assert.equal(events.length, jumps * (NX - 1));
    yield { name: 'span' + jumps, points, events };
  }
  yield* reversals();
}

function* reversals() {
  const face = 128, cut = face * DX;
  const value = Float64Array.of(cut), bits = new BigUint64Array(value.buffer);
  const centre = bits[0];
  function neighbour(steps) {
    bits[0] = centre + BigInt(steps);
    return value[0];
  }

  // Match span2's 382 events on one cut. Before the first 130 reversals
  // take one extra step away from the cut, or land exactly on it.
  const narrow = [], neutral = [];
  for (let i = 0; i <= 382; i++) {
    const side = i % 2 ? 1 : -1;
    const x = neighbour(side);
    narrow.push({ x });
    neutral.push({ x });
    if (i < 130) {
      narrow.push({ x: neighbour(2 * side) });
      neutral.push({ x: cut });
    }
  }
  const strict = crossings(narrow), bridges = crossings(neutral);
  assert.equal(strict.length, 382);
  assert.equal(bridges.length, strict.length);
  for (const [i, event] of strict.entries()) {
    assert.equal(event.face, face);
    assert.equal(event.from, event.to - 1);
    assert.deepStrictEqual(bridges[i], { ...event, from: event.from - Number(i < 130) });
  }
  yield { name: 'narrow', points: narrow, events: strict };
  yield { name: 'neutral', points: neutral, events: bridges };

  // Move only launch zero. One more record doubles the range buffer.
  const full = Array.from({ length: 513 }, (_, i) => ({ x: neighbour(i % 2 ? 1 : -1) }));
  const extra = [{ x: (face - 1.5) * DX }, ...full.slice(1)];
  const events = crossings(full), overflow = crossings(extra);
  assert.equal(events.length, 512);
  assert.deepStrictEqual(overflow, [{ face: face - 1, from: 0, to: 1, direction: 1 }, ...events]);
  yield { name: 'boundary512', points: full, events };
  yield { name: 'boundary513', points: extra, events: overflow };
}

function check({ name, points, events }) {
  const line = pack(points), reference = exhaustive(line);
  assert.deepStrictEqual(unpack(reference), events);
  assert.deepStrictEqual(range(line), reference);
  assert.deepStrictEqual(direct(line), reference);
  return { name, line, reference };
}

function write(dir) {
  if (new Uint8Array(Uint16Array.of(1).buffer)[0] !== 1) {
    throw new Error('Expected little-endian typed arrays');
  }
  for (const trial of spans()) {
    const { name, line, reference } = check(trial);
    const save = (file, array) => {
      Deno.writeFileSync(dir + '/' + name + file, new Uint8Array(array.buffer), { createNew: true });
    };
    save('.x.f64', line);
    save('.events.i32', reference);
  }
}

function time() {
  const cases = [...lines(), ...spans()].map(check);
  console.log('Task, median us per line, calls per batch, seven raw wall times in ms');
  console.log('Bytes exclude input, shared cuts, object headers and allocator overhead.');
  for (const { name, line, reference } of cases) {
    const plan = count(line);
    assert.deepStrictEqual(emit(plan), reference);
    // Range starts at 32 records. Track the live final scatter buffer
    // and all the discarded capacities, separately from the returned array.
    let capacity = 512, discarded = 0;
    while (capacity < reference.byteLength) {
      discarded += capacity;
      capacity *= 2;
    }
    const rangeBytes = capacity + 4 * NX;
    const directBytes = plan.ranks.byteLength + 2 * plan.offsets.byteLength;
    const bytes = 'output ' + reference.byteLength + ' B, direct scratch ' + directBytes +
      ' B, range scratch ' + rangeBytes + ' B plus discarded ' + discarded + ' B';
    group(name + ', ' + plan.total + ' events, ' + bytes, {
      exhaustive: () => exhaustive(line),
      range: () => range(line),
      direct: () => direct(line),
      count: () => count(line),
      emit: () => emit(plan),
    });
  }
}

if (import.meta.main) {
  if (!Deno.args.length) {
    time();
  } else if (Deno.args.length === 2 && Deno.args[0] === '--export') {
    write(Deno.args[1]);
  } else {
    throw new Error('Use placement.js [--export EXISTING_BUFFER_DIRECTORY]');
  }
}
