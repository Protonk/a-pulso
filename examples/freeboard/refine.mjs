// Optional spatial check. Node 24, one fresh process per scale (1, 3, 5).
// Change just the two grid constants in memory. Leave the browser files,
// length scales, hand stroke, observation point and physical tick alone.
import assert from 'node:assert/strict';
import { registerHooks } from 'node:module';

const scale = Number(process.argv[2]);
if (![1, 3, 5].includes(scale)) {
  throw new Error('Usage: node examples/freeboard/refine.mjs 1|3|5');
}
const solver = new URL('../../site/freeboard/fluid.js', import.meta.url);
const nx = 192 * scale, ny = 96 * scale;
const hook = registerHooks({
  load(url, context, next) {
    const file = next(url, context);
    if (url !== solver.href) {
      return file;
    }
    const source = String(file.source);
    const grid = 'NX = 192, NY = 96,';
    assert.equal(source.split(grid).length, 2);
    return { ...file, source: source.replace(grid, `NX = ${nx}, NY = ${ny},`) };
  },
});
const { trial, compare, DT, station } = await import('../../site/freeboard/toys.js');
const { NX, NY, DX, mixing, mixingAt, scuff } = await import(solver);
hook.deregister();
assert.equal(NX, nx);
assert.equal(NY, ny);
let wornCells = 0;
for (let k = 0; k < NX * NY; k++) {
  if (mixingAt(k) !== mixing) {
    wornCells++;
    assert.ok(Math.abs((k % NX + 0.5) * DX - scuff.x) < scuff.width / 2);
    assert.ok(Math.abs((Math.floor(k / NX) + 0.5) * DX - scuff.y) < scuff.width / 2);
  }
}
assert.equal(wornCells, scale ** 2);

// Odd factors preserve the original cell centre exactly.
const probe = station(163.5 * scale - 0.5, 48.5 * scale - 0.5);
const { pool, tape } = trial(undefined, { probe, dt: DT / 5 });
assert.equal(pool.time, 2.75);
console.log('Escaped by the edit (m³)', pool.escaped);
console.log(NX, NY, 'cell width (m)', DX, 'contrast (m/s)', tape.final.s);
console.log('Radius (m), playback, live, clock, means, contrasts, slope (mm/s)');
for (const radius of [0.1, 0.5]) {
  const { change: d, base, edited } = compare(pool, { probe, radius });
  console.log('Escaped by the finish (m³), base, edited', base.escaped, edited.escaped);
  assert.ok(Math.abs(d.playback - d.predicted) < 1e-12);
  assert.ok(Math.abs(d.live - d.playback - d.clock - d.means - d.contrasts) < 1e-12);
  console.log(
    radius,
    ...[d.playback, d.live, d.clock, d.means, d.contrasts, d.slope]
      .map((x) => (1000 * x).toFixed(5)),
  );
}
