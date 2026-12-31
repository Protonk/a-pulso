// Optional grid experiment. Use Node 24, one process per scale, as in
// examples/freeboard/refine.mjs. The running site stays on the ordinary grid.
import assert from 'node:assert/strict';
import { registerHooks } from 'node:module';

const scale = Number(process.argv[2]);
if (![1, 3, 5].includes(scale)) {
  throw new Error('Usage: node waterworks/refine.js 1|3|5 [experiment]');
}
const solver = new URL('../site/freeboard/fluid.js', import.meta.url);
const hook = registerHooks({
  load(url, context, next) {
    const file = next(url, context);
    if (url !== solver.href) {
      return file;
    }
    const original = 'NX = 192, NY = 96,';
    const source = String(file.source);
    assert.equal(source.split(original).length, 2);
    return {
      ...file,
      source: source.replace(original, `NX = ${192 * scale}, NY = ${96 * scale},`),
    };
  },
});
const { NX, NY } = await import(solver);
hook.deregister();
assert.equal(NX, 192 * scale);
assert.equal(NY, 96 * scale);

if (process.argv[3]) {
  const { compare } = await import('./compare.js');
  compare(process.argv[3]);
} else {
  await release();
}

async function release() {
  const { contrast } = await import('./bottle.js');
  const { prepare } = await import('./pool.js');
  // Keep the hand and motor at 120 Hz. The water can subdivide a tick.
  // Keep the physical dose, the piece of wall and both deadlines fixed.
  const { water } = prepare();
  const base = 10 / 192;
  const disk = { x: 191.5 * base, y: 65.5 * base, radius: 0.01, layer: 'upper', mg: 1 };
  // Also compare all grids at one common post-release rate.
  for (const hz of new Set([120 * scale, 240 * scale, 1200])) {
    const start = 3 * hz / 5;
    const result = contrast(water, {
      start,
      hz,
      end: 7 * hz / 10,
      crest: 1.46,
      doses: [{ ...disk, tick: start }],
    });
    assert.ok(result.reached);
    assert.equal(result.balance.delivered, 1);
    for (const deadline of [0.65, 0.70]) {
      let ml = 0, micrograms = 0;
      for (const { time, sends } of result.readings) {
        if (time > deadline) {
          break;
        }
        for (const { face, volume, mg } of sends) {
          if (NX + 64 * scale <= face && face < NX + 67 * scale) {
            ml += volume * 1e6;
            micrograms += mg * 1e3;
          }
        }
      }
      console.log(
        `${NX} × ${NY}, ${hz} Hz through ${deadline.toFixed(2)} s, ` +
          `${ml.toFixed(6)} mL, ${micrograms.toFixed(6)} µg`,
      );
    }
  }
}
