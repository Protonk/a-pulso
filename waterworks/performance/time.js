// deno run waterworks/performance/time.js [fold|spill]
// Warmed CPU comparisons. Each call creates its own output. Timed
// variants within one group cycle through the starting position.
import assert from 'node:assert/strict';
import { NX, NY } from '../../site/freeboard/fluid.js';
import { crossings } from '../addresses.js';
import { reverse } from '../source.js';
import { lines } from './fixtures.js';
import { exhaustive, makeCuts, makePrefixes, masks, pack, range, unpack } from './fold.js';
import { firstSpill } from './history.js';
import { prepareSeries } from './series.js';
import { compareTerms, fractions } from './dyadic.js';

const trials = 7, targetMs = 20;
let sink;

function sample(run, count) {
  const start = performance.now();
  for (let i = 0; i < count; i++) {
    sink = run();
  }
  const elapsed = performance.now() - start;
  assert.ok(sink !== undefined);
  return elapsed;
}

export function group(title, variants) {
  const rows = Object.entries(variants).map(([name, run]) => {
    sample(run, 2);
    let batch = 1;
    while (batch < 65536 && sample(run, batch) < targetMs) {
      batch *= 2;
    }
    return { name, run, batch, times: [] };
  });
  for (let round = 0; round < trials; round++) {
    for (let i = 0; i < rows.length; i++) {
      const row = rows[(round + i) % rows.length];
      row.times.push(sample(row.run, row.batch));
      sink = null;
    }
  }
  console.log('\n' + title);
  for (const { name, batch, times } of rows) {
    const median = times.toSorted((a, b) => a - b)[trials >> 1] * 1000 / batch;
    console.log(
      name.padEnd(21),
      median.toFixed(3).padStart(11),
      String(batch).padStart(6),
      times.map((x) => x.toFixed(3)).join(' '),
    );
  }
}

function timeFolds() {
  group('One-time tables', { cuts: makeCuts, prefixes: makePrefixes });
  for (const { name, points, events } of lines()) {
    const line = pack(points);
    for (const kernel of [exhaustive, range, masks]) {
      assert.deepStrictEqual(unpack(kernel(line)), events);
    }
    group(`${name}, ${line.length} positions, ${events.length} events`, {
      pack: () => pack(points),
      exhaustive: () => exhaustive(line),
      range: () => range(line),
      masks: () => masks(line),
      'original objects': () => crossings(points),
      'range objects': () => unpack(range(pack(points))),
      'masks objects': () => unpack(masks(pack(points))),
    });
  }
}

function timeSpill() {
  const recorded = firstSpill(), trial = prepareSeries(recorded);
  const scalar = (input) => reverse(new Float64Array(2 * NX * NY), input);
  const exact = fractions(recorded);
  const coefficients = trial.sparse();
  assert.deepStrictEqual(coefficients, trial.dense());
  assert.deepStrictEqual(
    coefficients,
    trial.masked(({ vertical, horizontal, scratchBytes }) => {
      console.log(
        'Masked visits, vertical and horizontal',
        vertical,
        horizontal,
        'scratch bytes',
        scratchBytes,
      );
    }),
  );
  assert.deepStrictEqual(trial.reverse(), scalar(recorded));
  const { counts, relativeEpsilons } = compareTerms(exact, coefficients);
  console.log('\nPositive coefficients by order', counts.join(' '));
  console.log('Maximum relative error bounded in multiples of 2^-52', relativeEpsilons);
  group('Preparation', {
    'water and capture': firstSpill,
    'validate and copy': () => prepareSeries(recorded),
  });
  group('Scalar response', {
    'full reverse': () => scalar(recorded),
    'sparse reverse': trial.reverse,
    'copy then sparse': () => prepareSeries(recorded).reverse(),
  });
  const outputs = recorded.at(-1).exits;
  const singles = outputs.map(({ cell }) => {
    const exits = outputs.map((e) => e.cell === cell ? e : { ...e, selected: 0 });
    return [...recorded.slice(0, -1), { exits }];
  });
  const three = (run) => outputs.map(({ cell }) => run.atCell(cell).reverse());
  assert.deepStrictEqual(three(trial), singles.map(scalar));
  group('Three separate scalar queries on one capture, per complete set', {
    'full reverse x3': () => singles.map(scalar),
    'sparse reverse x3': () => three(trial),
    'copy once, sparse x3': () => three(prepareSeries(recorded)),
  });
  group('Coefficient fields and checks', {
    dense: trial.dense,
    sparse: trial.sparse,
    masked: trial.masked,
    'copy then sparse': () => prepareSeries(recorded).sparse(),
    'copy then masked': () => prepareSeries(recorded).masked(),
    'support only': trial.support,
    'exact fractions': () => fractions(recorded),
  });
  group('Full scalar query from rest, including water and capture', {
    'full reverse': () => scalar(firstSpill()),
    'sparse reverse': () => prepareSeries(firstSpill()).reverse(),
  });
}

if (import.meta.main) {
  const [which = 'all'] = Deno.args;
  if (Deno.args.length > 1 || !['fold', 'spill', 'all'].includes(which)) {
    throw new Error('Choose fold, spill or all');
  }
  console.log('Deno', Deno.version.deno, 'V8', Deno.version.v8, Deno.build.target);
  console.log('Task, median us per call, calls per batch, seven raw wall times in ms');
  if (which !== 'spill') {
    timeFolds();
  }
  if (which !== 'fold') {
    timeSpill();
  }
}
