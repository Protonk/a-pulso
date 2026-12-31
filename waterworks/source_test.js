import assert from 'node:assert/strict';
import { DT, DX, NX, NY } from '../site/freeboard/fluid.js';
import { doseAt } from './dose.js';
import { discharge, transport } from './dye.js';
import { prepare, run } from './pool.js';
import { captureExits, captureSweep, reverse, sources } from './source.js';

const cells = NX * NY, area = DX * DX;
const layers = () => new Float64Array(2 * cells);
const near = (x, y, eps = 1e-14) => assert.ok(Math.abs(x - y) <= eps, `${x} vs ${y}`);

// Only the last two cells on the far row exchange water. A mirrored end
// leaves the rightmost cell free to spill later through both of its faces.
function counterflow() {
  const field = () => new Float64Array(cells);
  const contrast = field(), excess = field();
  contrast[NX - 2] = 1;
  excess[NX - 2] = -1 / 8;
  excess[NX - 1] = 1 / 8;
  return {
    alongX: true,
    dt: DX / 8,
    h: field().fill(1),
    depth: field().fill(1),
    mass: field(),
    contrast,
    excess,
  };
}

Deno.test('two corner spills distinguish a dose before and after the sweep', () => {
  const k = NX - 1;
  const corner = (depth) => [k, NX].map((face) => ({ cell: k, face, depth, volume: depth * area / 8 }));
  const s = counterflow(), first = corner(1), second = corner(3 / 4);
  const face = (send) => send.face === k;
  const exits = [captureExits(first, 1, face), captureExits(second, 2, face)];
  const after = reverse(layers(), exits);
  near(after[k], 3 / 8);
  near(after[cells + k], 1 / 16);
  const sweep = captureSweep(s);
  const before = reverse(layers(), [sweep, ...exits]);
  near(before[k - 1], 49 / 1152);
  near(before[cells + k], 7 / 128);

  const all = [sweep, captureExits(first, 1, () => true), captureExits(second, 2, () => true)];
  const both = reverse(layers(), all);
  assert.deepEqual(both, before.map((x) => x * 2));
  assert.ok(reverse(layers().fill(1), all).every((x) => x === 1));

  const dye = layers(), d0 = 2, d1 = 3;
  dye[k - 1] = d0;
  transport(dye, s, layers());
  near(dye[k], d0 / 9);
  near(dye[cells + k], d0 / 72);
  dye[cells + k] += d1;
  const a = discharge(dye, first), b = discharge(dye, second);
  near(a.recovered[0] + b.recovered[0], d0 * before[k - 1] + d1 * after[cells + k]);
});

// Compare the selected volume and recovered mass against direct sends
// and an independent forward computation on the live sweep buffers.
function check(water, options, select, weights, dye) {
  const scratch = layers();
  let predicted = 0, supplied = 0, volume = 0, recovered = 0;
  for (let i = 0; i < weights.length; i++) {
    assert.ok(weights[i] >= 0 && weights[i] <= 1);
    supplied += weights[i] * water.fields[i % cells] * area / 2;
    predicted += weights[i] * dye[i];
  }
  run(water, {
    ...options,
    afterSweep(s) {
      transport(dye, s, scratch);
    },
    afterExits(sends, time) {
      const out = discharge(dye, sends);
      for (const [i, send] of sends.entries()) {
        if (select(send, time)) {
          volume += send.volume;
          recovered += out.recovered[i];
        }
      }
    },
  });
  near(volume, supplied, 1e-16);
  near(recovered, predicted);
  return { volume, recovered };
}

Deno.test('the first spill gets water from the wall and none from the last hand cell', () => {
  const { water } = prepare(), options = { end: 78, crest: 1.46 };
  const first = ({ face }, time) => time === 0.65 && face >= 256 && face <= 258;
  const weights = sources(water, options, first);
  assert.deepEqual(sources(water, options, first, 1), weights);
  for (const [i, j, expected] of [[182, 86, 0], [191, 65, 0.23465508844]]) {
    const dye = layers();
    const x = (i + 0.5) * DX, y = (j + 0.5) * DX;
    const dose = doseAt({ x, y, radius: 0.01, layer: 'upper', tick: 72, mg: 1 }, 120);
    assert.equal(dose(dye, 72).delivered, 1);
    const { volume, recovered } = check(water, options, first, weights, dye);
    near(1e6 * volume, 0.807148771743, 1e-10);
    near(1000 * recovered, expected, 1e-10);
    if (expected === 0) {
      assert.equal(weights[j * NX + i], 0);
    }
  }
});

Deno.test('an unselected spill changes what the second one receives from below', () => {
  const { water } = prepare({ tick: 0 });
  const second = ({ face }, time) => face === 85 && time === 2 * DT;
  for (const time of [DT, 2 * DT]) {
    const settings = [{ time, crest: 1 }, { time: 3 * DT, crest: Infinity }];
    const options = { end: 5, settings };
    const weights = sources(water, options, second, 1);
    assert.deepEqual(weights, sources(water, options, second));
    // Start clear above and at 1 mg/L below.
    const dye = layers().fill(1.12 * area * 500, cells);
    const { volume, recovered } = check(water, options, second, weights, dye);
    assert.ok(volume > 0);
    near(recovered / (1000 * volume), time === DT ? 0.010928381998919 : 0);
  }
});

Deno.test('checkpoint replay preserves a retimed launch and a single corner face', () => {
  const { water } = prepare(), options = { start: 73, xFirst: true, end: 106, crest: 1.62 };
  const corner = ({ face }, time) => face === 287 && time > 0.85;
  const weights = sources(water, options, corner, 3);
  assert.deepEqual(weights, sources(water, options, corner, 33));
  const dye = layers().map((_, i) => (i % 17) / 17);
  const { recovered } = check(water, options, corner, weights, dye);
  assert.ok(recovered > 0);
});

Deno.test('source checks reject unavailable continuations and invalid donors', () => {
  const { water } = prepare({ tick: 0 });
  const select = () => true;
  assert.throws(() => sources(water, { end: 2, budget: 1 }, select));
  assert.throws(() => sources(water, { end: 2 }, select, 0));
  assert.throws(() => sources(water, { end: 2, beforeSpill: () => 1 }, select));
  const s = counterflow();
  s.mass[1] = -5;
  assert.throws(() => captureSweep(s), /Inconsistent/);
  s.depth[1] += 5 / 8;
  s.mass[2] = 5;
  assert.throws(() => captureSweep(s), /Overspent/);
  const send = { cell: 0, face: 0, depth: 1, volume: area / 2 };
  assert.throws(() => captureExits([send, send], 0, select));
  assert.throws(() => captureExits([send, { ...send, face: 480 }], 0, select));
});
