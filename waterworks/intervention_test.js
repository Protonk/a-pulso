import assert from 'node:assert/strict';
import { DT, DX, NX, NY, Pool } from '../site/freeboard/fluid.js';
import { contrast } from './bottle.js';
import { capture } from './pool.js';
import { sources } from './source.js';

const cells = NX * NY, half = DX * DX * 500 * 1.12; // litres at rest
const masses = () => new Float64Array(2 * cells);
const near = (x, y, tolerance = 1e-12) => assert.ok(Math.abs(x - y) < tolerance, `${x} vs ${y}`);

Deno.test('a push can cause a spill without supplying any of the spilled water', () => {
  const initial = masses();
  for (const offset of [0, cells]) {
    initial.fill(half, offset + NX, offset + 2 * NX);
  }
  function spill(a, b) {
    const pool = new Pool(1.09);
    pool.my.fill(0.5 + a, 0, NX);
    pool.my.fill(b, NX, 2 * NX);
    pool.sy.fill((Math.SQRT2 - 1) * a, 0, NX);
    pool.sy.fill((Math.SQRT2 - 1) * b, NX, 2 * NX);
    const { readings } = contrast(capture(pool), {
      end: 1,
      crest: pool.crest,
      initial,
      curtain: { axis: 'y', line: 1 },
    });
    assert.equal(readings.length, 1);
    const { crossing, sends } = readings[0];
    // The first y sweep moves both layers away from the far wall.
    const d = a + b;
    for (const [layer, sign] of [[crossing.upper, 1], [crossing.lower, -1]]) {
      const rate = (0.5 + d + sign * (Math.SQRT2 - 1) * d) / 4;
      near(layer.plus, rate * NX * DX * DT * 1000);
      assert.equal(layer.minus, 0);
    }
    const far = sends.filter((s) => s.face < NX);
    assert.ok(far.every((s) => s.mg === 0));
    assert.ok(sends.some((s) => s.face >= NX && s.mg > 0));
    return far.reduce((sum, s) => sum + s.volume, 0) * 1e6;
  }
  const both = spill(0.08, -0.25), row0 = spill(0.08, 0);
  const row1 = spill(0, -0.25), neither = spill(0, 0);
  near(both, 30.688, 0.0005);
  assert.equal(row0, 0);
  near(row1, 142.075, 0.0005);
  assert.equal(neither, 0);
  const remove0 = both - row1, remove1 = both - row0;
  near(remove0, -111.39, 0.005);
  assert.ok(remove0 + remove1 < 0 && both - neither > 0);
});

const settings = ({ readings }) => readings.map(({ time, crest }) => ({ time, crest }));
const at = (reading, lane) => reading.sends.find((s) => s.face === lane);

Deno.test('removing a remote trigger changes the live gate and leaves a replay open', () => {
  const water = capture(new Pool());
  const gate = { face: 85, above: 0, open: 1 };
  const trigger = masses(), marker = masses();
  trigger[85] = marker[90] = half;
  const live = contrast(water, { end: 2, gate, initial: trigger });
  const recorded = settings(live);
  assert.deepEqual(recorded, [{ time: DT, crest: Infinity }, { time: 2 * DT, crest: 1 }]);
  const cup = at(live.readings[1], 90);
  near(cup.volume * 1e6, 30.760, 0.0005);
  assert.equal(cup.mg, 0);
  assert.ok(live.balance.escaped > 0);

  const withheld = contrast(water, { end: 2, gate });
  assert.ok(withheld.readings.every((r) => r.crest === Infinity && !r.sends.length));
  const fixed = { end: 2, settings: recorded };
  const replay = contrast(water, fixed);
  assert.deepEqual(replay.steps, live.steps);
  assert.deepEqual(replay.water, live.water);
  assert.deepEqual(at(replay.readings[1], 90), cup);

  // Apply an invisible second colour on the recorded history. Recompute
  // the source fractions when the live gate chooses a different history.
  const marked = contrast(water, { ...fixed, initial: marker });
  const mass = at(marked.readings[1], 90).mg;
  near(mass, 1000 * cup.volume);
  const select = (send) => send.face === 90;
  const open = sources(water, fixed, select);
  assert.equal(open[85], 0);
  near(open[90] * marker[90], mass);
  const closed = sources(water, { end: 2, settings: settings(withheld) }, select);
  assert.ok(closed.every((w) => w === 0));
});

Deno.test('spilling clear water can make the next dye bell ring', () => {
  const water = capture(new Pool()), initial = masses().fill(half, cells);
  const gate = { face: 85, above: 0.005, open: 1 };
  const sealed = contrast(water, { end: 2, gate, initial });
  assert.deepEqual(sealed.readings.map((r) => r.concentration), [0, 0]);
  const open = contrast(water, { end: 2, gate, initial, crest: 1 });
  const [first, second] = open.readings;
  assert.equal(at(first, 85).mg, 0);
  assert.deepEqual(open.readings.map((r) => r.concentration >= 0.005), [false, true]);
  const cup = at(second, 85);
  near(cup.mg / (1000 * cup.volume), second.concentration);
  near(second.concentration, 0.01093, 0.000005);
});

Deno.test('a dye threshold on the second spill is nonmonotone in rim height', () => {
  const water = capture(new Pool()), initial = masses().fill(half, 0, cells);
  const concentrations = [1, 1.10, 1.12].map((crest) => {
    const { readings } = contrast(water, { end: 2, initial, crest });
    assert.equal(readings.length, 2);
    const cup = at(readings[1], 85);
    return cup && cup.mg / (1000 * cup.volume);
  });
  near(concentrations[0], 0.98907, 0.000005);
  near(concentrations[1], 0.99929, 0.000005);
  assert.equal(concentrations[2], undefined);
  assert.deepEqual(concentrations.map((c) => c !== undefined && c >= 0.995), [false, true, false]);
});
