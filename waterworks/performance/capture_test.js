import assert from 'node:assert/strict';
import { DX, NX, NY } from '../../site/freeboard/fluid.js';
import { compareTerms, fractions } from './dyadic.js';
import { fixtures } from './fixtures.js';
import { firstSpill } from './history.js';
import { prepareSeries } from './series.js';

const cells = NX * NY;

Deno.test('exact binary fractions resolve every positive term on the captured release', () => {
  const steps = firstSpill();
  const exact = fractions(steps);
  const fields = prepareSeries(steps).sparse();
  const { counts, relativeEpsilons } = compareTerms(exact, fields);
  assert.deepStrictEqual(counts, [89, 88, 89, 84, 85, 80, 81, 76, 74, 55, 52, 35, 8, 0, 0, 0, 0]);
  // A regression bound for this one history. Never discard a small term.
  assert.ok(relativeEpsilons <= 16);
  assert.equal(exact.table.size, 177);
  fields[12][11515] = 0;
  assert.throws(() => compareTerms(exact, fields), /Support changed/);
});

Deno.test('exact numerators survive a product below the binary64 range', () => {
  const steps = Array.from({ length: 16 }, (_, j) => {
    const exchange = new Float64Array(cells);
    exchange[0] = j % 2 === 0 ? Number.MIN_VALUE : -Number.MIN_VALUE;
    return { face: new Float64Array(2 * cells), stride: 1, exchange };
  });
  const half = DX * DX / 2;
  steps.push({ exits: [{ cell: 0, selected: half, lost: half, depth: 1 }] });
  const trial = prepareSeries(steps);
  assert.equal(trial.sparse()[16][0], 0);
  assert.ok(trial.support()[0] & (1 << 16));
  const { table, denominator } = fractions(steps);
  assert.equal(table.get(0).get(16) << (1074n * 16n), denominator);
});

Deno.test('portable buffer manifest describes every file and matches the original response', () => {
  const files = new Map();
  fixtures((name, bytes) => {
    assert.ok(!files.has(name));
    files.set(name, bytes);
  });
  const manifest = JSON.parse(new TextDecoder().decode(files.get('manifest.json')));
  assert.equal(manifest.strides.length, 16);
  assert.equal(manifest.endian, 'little');
  assert.equal(files.size, 1 + Object.keys(manifest.files).length);
  for (const [name, { bytes, elements }] of Object.entries(manifest.files)) {
    assert.equal(files.get(name).length, bytes);
    assert.equal(elements * (name.endsWith('.f64') ? 8 : 4), bytes);
  }
  assert.equal(manifest.files['cuts.f64'].elements, NX - 1);
  assert.equal(manifest.files['attached.events.i32'].elements, 4 * 17);
  assert.equal(manifest.files['zigzag.events.i32'].elements, 4 * 512 * 191);
  assert.equal(manifest.files['response.f64'].elements, 2 * cells);
  assert.equal(manifest.files['16.order.f64'].elements, 2 * cells);
});

Deno.test('the three final cells have distinct queries with additive exact coefficients', () => {
  const history = firstSpill();
  const run = prepareSeries(history);
  const full = fractions(history);
  const parts = history.at(-1).exits.map(({ cell }) => {
    const exits = history.at(-1).exits.map((e) => e.cell === cell ? e : { ...e, selected: 0 });
    const selection = [...history.slice(0, -1), { exits }];
    const separate = prepareSeries(selection);
    assert.deepStrictEqual(run.atCell(cell).reverse(), separate.reverse());
    const exact = fractions(selection);
    const fields = run.atCell(cell).sparse();
    assert.deepStrictEqual(fields, separate.dense());
    assert.ok(compareTerms(exact, fields).relativeEpsilons <= 16);
    return exact.table;
  });
  assert.throws(() => run.atCell(0), /selected/);
  for (const component of parts) {
    for (const [i, row] of component) {
      for (const k of row.keys()) {
        assert.ok(full.table.get(i)?.has(k));
      }
    }
  }
  for (const [i, row] of full.table) {
    for (const [k, amount] of row) {
      assert.equal(parts.reduce((sum, t) => sum + (t.get(i)?.get(k) ?? 0n), 0n), amount);
    }
  }
});
