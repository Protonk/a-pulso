import assert from 'node:assert/strict';
import { NX, NY, Pool } from '../site/freeboard/fluid.js';
import { makeHoop } from '../site/freeboard/hoop.js';
import { capture, prepare, run } from './pool.js';

const names = ['h', 'mx', 'my', 'sx', 'sy'];
const size = NX * NY;
const near = (x, y) => assert.ok(Math.abs(x - y) < 1e-12, `${x} vs ${y}`);

// Play the moving trial directly. At release leave the queued
// stroke and rotor behind and continue with just the water.
function moving(tick) {
  const pool = new Pool(), hoop = makeHoop({ x: 7.9, y: 2.9 });
  pool.hand.feed(0, 6.8, 1.8, true);
  pool.hand.feed(0.45, 9.5, 4.5);
  pool.hand.feed(0.7, 9.5, 4.5, true);
  pool.hand.feed(0.95, 8.1, 4.7);
  while (pool.tick < tick) {
    if (pool.time >= 0.5) {
      if (pool.time === 0.75) {
        hoop.free();
      }
      hoop.couple(pool);
    }
    pool.step();
  }
  const released = new Pool();
  for (const name of names) {
    released[name].set(pool[name]);
  }
  released.tick = pool.tick;
  released.escaped = pool.escaped;
  return released;
}

function sameWater(water, pool, hz = 120) {
  assert.equal(water.tick, pool.tick);
  assert.equal(water.hz, hz);
  assert.equal(water.xFirst, pool.tick % 2 === 1);
  assert.equal(water.escaped, pool.escaped);
  assert.ok(water.fields instanceof Float64Array);
  assert.equal(water.fields.length, 5 * size);
  for (const [i, name] of names.entries()) {
    assert.deepEqual(water.fields.subarray(i * size, (i + 1) * size), pool[name], name);
  }
}

Deno.test('capture copies an ordinary pool between ticks on its own clock', () => {
  const pool = new Pool(1.1, 1 / 123);
  pool.my.fill(0.5, 0, NX);
  pool.step();
  const water = capture(pool);
  sameWater(water, pool, 123);
  assert.ok(water.escaped > 0 && water.xFirst);
  pool.step();
  sameWater(run(water, { end: 2, crest: pool.crest }).water, pool, 123);
  assert.throws(() => capture(new Pool(1.1, 1 / 120.5)), RangeError);
});

Deno.test('a short first substep keeps its duration when dated from zero', () => {
  const pool = new Pool();
  pool.mx.fill(94);
  const { steps } = run(capture(pool), { end: 1 });
  assert.ok(steps.length > 1);
  assert.equal(steps[0].time, steps[0].dt);
  assert.equal(steps.at(-1).time, pool.tickSeconds);
});

Deno.test('preparation stops at the last reached tick and preserves previous losses', () => {
  const limited = prepare({ tick: 100, budget: 85 });
  assert.equal(limited.reached, false);
  const { water, reached } = prepare({ tick: 85 });
  assert.equal(reached, true);
  assert.deepEqual(limited.water, water);
  const pool = moving(85);
  sameWater(water, pool);
  assert.ok(water.escaped > 0);
  const resumed = run(water, { crest: 1.46, end: 95 });
  while (pool.tick < 95) {
    pool.step();
  }
  sameWater(resumed.water, pool);
  assert.ok(resumed.water.escaped > water.escaped);
  const live = prepare({ tick: 95 });
  sameWater(live.water, moving(95));
  assert.notEqual(resumed.water.escaped, live.water.escaped);
});

Deno.test('each accepted pair records the pre-spill rim, time and actual sends', () => {
  const { water } = prepare(), pool = moving(72);
  sameWater(water, pool);
  const { steps, reached, water: final } = run(water, { end: 78, crest: 1.46 });
  assert.equal(reached, true);
  assert.equal(steps.length, 8);
  let i = 0;
  const sends = [];
  pool.out = (side, lane, volume) => {
    sends.push({ face: [0, NX, NX + NY, 2 * NX + NY][side] + lane, volume });
  };
  while (pool.tick < 78) {
    let time = pool.time;
    pool.step({
      afterTransport({ h }, dt) {
        const row = steps[i];
        time += dt;
        near(row.time, time);
        assert.equal(row.dt, dt);
        assert.ok(row.rim instanceof Float64Array);
        assert.equal(row.rim.length, 2 * (NX + NY));
        for (let x = 0; x < NX; x++) {
          assert.equal(row.rim[x], h[x]);
          assert.equal(row.rim[NX + NY + x], h[size - NX + x]);
        }
        for (let y = 0; y < NY; y++) {
          assert.equal(row.rim[NX + y], h[(y + 1) * NX - 1]);
          assert.equal(row.rim[2 * NX + NY + y], h[y * NX]);
        }
      },
      afterSpill() {
        assert.deepEqual(steps[i++].sends, sends);
        sends.length = 0;
      },
    });
  }
  assert.equal(i, steps.length);
  const first = steps.find((row) => row.sends.length);
  assert.equal(first.time, 0.65);
  assert.deepEqual(first.sends.map(({ face }) => face), [256, 257, 258]);
  assert.equal((final.escaped * 1e6).toFixed(6), '0.807149');
  sameWater(final, pool);
});

Deno.test('a silent prefix can be resumed, and an early spill survives interruption', () => {
  const { water } = prepare();
  const trial = { crest: 1.46, end: 79 };
  const stopped = run(water, { ...trial, budget: 5 });
  assert.equal(stopped.reached, false);
  assert.ok(stopped.steps.every((row) => !row.sends.length));
  assert.deepEqual(run(water, { ...trial, end: 77 }), { ...stopped, reached: true });
  const wet = run(stopped.water, { ...trial, budget: 1 });
  assert.equal(wet.reached, false);
  assert.ok(wet.steps.at(-1).sends.length > 0);
  assert.deepEqual(run(wet.water, trial).water, run(water, trial).water);
  const parked = run(water, { ...trial, budget: 0 });
  assert.deepEqual(parked, { reached: false, water, steps: [] });
  parked.water.fields[0] = 0;
  assert.ok(water.fields[0] > 0);
});

Deno.test('retiming keeps the next sweep unless explicitly reversed', () => {
  const { water } = prepare(), original = water.fields.slice();
  const a = run(water, { end: 78, crest: 1.46 });
  const later = { start: 73, end: 79, crest: 1.46 };
  const b = run(water, later);
  assert.deepEqual(b.water, { ...a.water, tick: 79 });
  assert.equal(b.steps.at(-1).time, 79 / 120);
  const c = run(water, { ...later, xFirst: true });
  assert.equal(c.water.xFirst, true);
  assert.deepEqual(c.steps.at(-1).sends.map(({ face }) => face), [257, 258]);
  assert.deepEqual(water.fields, original);
  a.water.fields.fill(0);
  a.steps.at(-1).rim.fill(0);
  assert.ok(b.water.fields[0] > 0 && b.steps.at(-1).rim[0] > 0);
});

Deno.test('sealed peak includes both corner faces and equality stays dry', () => {
  const { water } = prepare();
  const sealed = run(water, { end: 180 });
  const peak = Math.max(...sealed.steps.map(({ rim }) => Math.max(...rim)));
  near(peak, 1.6352207697140975);
  const at = sealed.steps.find(({ rim }) => rim.includes(peak));
  assert.equal(at.time, 0.875);
  assert.deepEqual([...at.rim.keys()].filter((i) => at.rim[i] === peak), [287, 479]);
  assert.deepEqual(run(water, { end: 180, crest: peak }), sealed);
  const fine = run(water, { hz: 240, start: 144, end: 360 });
  assert.equal(fine.water.hz, 240);
  assert.equal(fine.steps.at(-1).time, 1.5);
  const high = Math.max(...fine.steps.map(({ rim }) => Math.max(...rim)));
  assert.ok(high > 1.62 && high < 1.63);
});

Deno.test('reject invalid clocks, crests and damaged releases', () => {
  assert.throws(() => prepare({ tick: -1 }), RangeError);
  assert.throws(() => prepare({ budget: 0.5 }), RangeError);
  const { water } = prepare({ tick: 0 });
  for (
    const options of [
      { start: 2, end: 1 },
      { end: 0.5 },
      { hz: 60 },
      { hz: 120.5 },
      { budget: -1 },
      { xFirst: 0 },
      { crest: NaN },
      { crest: -0.1 },
    ]
  ) {
    assert.throws(() => run(water, { end: 1, ...options }), RangeError);
  }
  for (
    const bad of [
      { tick: -1 },
      { escaped: -1 },
      { escaped: Infinity },
      { xFirst: 1 },
      { fields: water.fields.subarray(1) },
      { fields: Float32Array.from(water.fields) },
      { fields: water.fields.with(0, 0) },
      { fields: water.fields.with(-1, NaN) },
    ]
  ) {
    assert.throws(() => run({ ...water, ...bad }, { end: 1 }), RangeError);
  }
});

Deno.test('reject a rounded-away deadline or a discharge that underflows to zero', () => {
  const { water } = prepare({ tick: 0 });
  const start = 9_007_199_254_740_988, end = start + 1;
  assert.equal(start / water.hz, end / water.hz);
  assert.throws(() => run(water, { start, end, budget: 0 }), /deadline/);
  water.fields.fill(1e-220, 0, size);
  assert.throws(() => run(water, { end: 1, crest: 0 }), /outlet volume/);
});
