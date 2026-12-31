// The two acquisition routes use the same reader after preparation.
// Never time a query until both have matched the full-grid controls.
import assert from 'node:assert/strict';
import { DX, NX, NY } from '../../site/freeboard/fluid.js';
import { reverse } from '../source.js';
import { captureHistory, captureReader, prepareReader } from './reader.js';
import { control } from './reader_control.js';
import { group } from './time.js';

function scalar(records) {
  return reverse(new Float64Array(2 * NX * NY), records);
}

function atCell(records, cell) {
  const exits = records.at(-1).exits.map((e) => e.cell === cell ? e : { ...e, selected: 0 });
  return [...records.slice(0, -1), { exits }];
}

function check(end) {
  const records = captureHistory(end), copied = prepareReader(records), owned = captureReader(end);
  assert.deepStrictEqual(copied.outlets, owned.outlets);
  const queries = [undefined, ...owned.outlets];
  for (const cell of queries) {
    const input = cell === undefined ? records : atCell(records, cell);
    const weights = scalar(input), orders = control(input);
    for (const reader of [owned, copied]) {
      assert.deepStrictEqual(
        new BigUint64Array(reader.reverse(cell).buffer),
        new BigUint64Array(weights.buffer),
      );
      assert.deepStrictEqual(reader.support(cell), orders);
    }
  }
  const counts = Array(owned.degree + 1).fill(0);
  for (let mask of owned.support()) {
    for (let i = 0; mask; mask >>= 1n, i++) {
      counts[i] += Number(mask & 1n);
    }
  }
  const bytes = records.reduce(
    (total, step) => total + (step.exits ? 0 : step.face.byteLength + step.exchange.byteLength),
    0,
  );
  console.log('\nTick', end, 'sweeps', owned.sweeps, 'discharges', owned.discharges, 'array bytes', bytes);
  console.log('Checked together and separately', owned.outlets.join(' '));
  console.log('Supported addresses by order', counts.join(' '));
  if (owned.discharges > 1) {
    const skipped = records.filter((s, i) => !s.exits || i === records.length - 1);
    const wrong = scalar(skipped), weights = owned.reverse(), orders = owned.support();
    let changed = 0, worst = 0;
    for (let i = 0; i < weights.length; i++) {
      if (!Object.is(weights[i], wrong[i])) {
        changed++;
      }
      if (Math.abs(weights[i] - wrong[i]) > Math.abs(weights[worst] - wrong[worst])) {
        worst = i;
      }
    }
    const masks = control(skipped).filter((mask, i) => mask !== orders[i]).length;
    console.log('Omitting earlier exits changes', changed, 'weights and', masks, 'order masks');
    console.log('Largest absolute change at address', worst, 'from', weights[worst], 'to', wrong[worst]);
  }
  return { end, records, owned, copied };
}

function save(dir, { end, records, owned }) {
  if (new Uint8Array(Uint16Array.of(1).buffer)[0] !== 1) {
    throw new Error('Expected little-endian typed arrays');
  }
  const prefix = 'release-' + end;
  function write(suffix, data) {
    const file = prefix + suffix;
    Deno.writeFileSync(dir + '/' + file, new Uint8Array(data.buffer, data.byteOffset, data.byteLength), {
      createNew: true,
    });
    return file;
  }
  const steps = records.map(({ exits, stride, face, exchange }, k) => {
    if (exits) {
      return { exits };
    }
    return {
      stride,
      face: write('.' + k + '.face.f64', face),
      exchange: write('.' + k + '.exchange.f64', exchange),
    };
  });
  const readings = [undefined, ...owned.outlets].map((cell) => {
    const name = '.' + (cell ?? 'all');
    return {
      cell: cell ?? null,
      response: write(name + '.response.f64', owned.reverse(cell)),
      support: write(name + '.support.u64', owned.support(cell)),
    };
  });
  const manifest = { version: 1, endian: 'little', nx: NX, ny: NY, dx: DX, end, steps, readings };
  write('.json', new TextEncoder().encode(JSON.stringify(manifest, null, 2) + '\n'));
}

function time({ end, records, copied, owned }) {
  const cell = end === 78 ? 12671 : 13055;
  const single = atCell(records, cell), singles = owned.outlets.map((i) => atCell(records, i));
  const every = (reader) => reader.outlets.map((i) => reader.reverse(i));
  console.log('\nTick', end, 'one cell', cell, 'set size', singles.length);
  group('Acquisition, including water from rest except copy alone', {
    'capture only': () => captureHistory(end),
    'capture and copy': () => prepareReader(captureHistory(end)),
    'private capture': () => captureReader(end),
    'checked copy alone': () => prepareReader(records),
  });
  group('One scalar query on an existing history', {
    'full reverse': () => scalar(single),
    'copy and read': () => prepareReader(records).reverse(cell),
    'prepared copy': () => copied.reverse(cell),
    'private capture': () => owned.reverse(cell),
  });
  group('Every cell separately, per set on an existing history', {
    'full reverse': () => singles.map(scalar),
    'copy once and read': () => every(prepareReader(records)),
    'prepared copy': () => every(copied),
    'private capture': () => every(owned),
  });
  group('Joint reading, all final outlets on one prepared history', {
    'full reverse': () => scalar(records),
    'sparse reverse': () => owned.reverse(),
    'full support': () => control(records),
    'parity support': () => owned.support(),
    'coefficient fields': () => owned.masked(),
  });
  group('One query and a separate set of queries, each starting from rest', {
    'full one': () => scalar(atCell(captureHistory(end), cell)),
    'checked one': () => prepareReader(captureHistory(end)).reverse(cell),
    'private one': () => captureReader(end).reverse(cell),
    'checked set': () => every(prepareReader(captureHistory(end))),
    'private set': () => every(captureReader(end)),
  });
}

if (import.meta.main) {
  if (!Deno.args.length) {
    const cases = [78, 84].map(check);
    console.log('Task, median us per call or set, calls per batch, seven raw wall times in ms');
    cases.forEach(time);
  } else if (Deno.args.length === 2 && Deno.args[0] === '--export') {
    save(Deno.args[1], check(84));
  } else {
    throw new Error('Use reuse.js [--export EXISTING_BUFFER_DIRECTORY]');
  }
}
