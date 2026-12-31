// Ship the actual cuts and signed transfer fractions to another runtime.
import assert from 'node:assert/strict';
import { DX, NX, NY } from '../../site/freeboard/fluid.js';
import { crossings, fold, release } from '../addresses.js';
import { exhaustive, pack, unpack } from './fold.js';
import { firstSpill } from './history.js';
import { prepareSeries } from './series.js';

export function* lines() {
  for (const detached of [false, true]) {
    const { points, events } = fold(detached);
    yield { name: detached ? 'detached' : 'attached', points, events };
  }
  const points = Array.from({ length: 513 }, (_, i) => ({ x: i % 2 ? NX * DX : 0 }));
  yield { name: 'zigzag', points, events: crossings(points) };
  const touch = [];
  for (const face of [1, 32, 64, 96, 128, 160, 180, 191]) {
    const x = Float64Array.of(face * DX);
    const bits = new BigUint64Array(x.buffer);
    bits[0]--;
    const left = x[0];
    bits[0] += 2n;
    const right = x[0];
    const cut = face * DX;
    for (const value of [left, cut, cut, right, cut, right, cut, left]) {
      touch.push({ x: value });
    }
  }
  yield { name: 'touch', points: touch, events: crossings(touch) };
}

export function fixtures(write) {
  if (new Uint8Array(Uint16Array.of(1).buffer)[0] !== 1) {
    throw new Error('Expected little-endian typed arrays');
  }
  const files = {};
  function emit(name, data) {
    files[name] = { bytes: data.byteLength, elements: data.length };
    write(name, new Uint8Array(data.buffer, data.byteOffset, data.byteLength));
  }
  emit('cuts.f64', Float64Array.from({ length: NX - 1 }, (_, i) => (i + 1) * DX));
  for (const { name, points, events } of lines()) {
    const line = pack(points), output = exhaustive(line);
    assert.deepStrictEqual(unpack(output), events);
    emit(name + '.x.f64', line);
    emit(name + '.events.i32', output);
  }

  const transfers = firstSpill();
  const strides = [];
  for (const [i, step] of transfers.slice(0, -1).entries()) {
    const prefix = String(i).padStart(2, '0');
    strides.push(step.stride);
    emit(prefix + '.face.f64', step.face);
    emit(prefix + '.exchange.f64', step.exchange);
  }
  const exits = transfers.at(-1).exits;
  const selected = new Float64Array(2 * NX * NY);
  for (const { cell, depth, selected: amount } of exits) {
    selected[cell] = amount / (depth * (DX * DX) / 2);
  }
  emit('terminal.f64', selected);
  const run = prepareSeries(transfers);
  const weights = release(8).weights;
  assert.deepStrictEqual(run.reverse(), weights);
  emit('response.f64', weights);
  emit('support.u32', run.support());
  const fields = run.dense();
  assert.deepStrictEqual(run.sparse(), fields);
  for (const [i, field] of fields.entries()) {
    emit(String(i).padStart(2, '0') + '.order.f64', field);
  }
  const manifest = { version: 1, endian: 'little', nx: NX, ny: NY, dx: DX, strides, exits, files };
  write('manifest.json', new TextEncoder().encode(JSON.stringify(manifest, null, 2) + '\n'));
}

if (import.meta.main) {
  const [dir] = Deno.args;
  if (Deno.args.length !== 1 || !dir) {
    throw new Error('Choose a new directory for the binary fixtures');
  }
  Deno.mkdirSync(dir);
  fixtures((name, data) => Deno.writeFileSync(dir + '/' + name, data, { createNew: true }));
}
