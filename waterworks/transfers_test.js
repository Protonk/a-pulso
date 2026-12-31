import assert from 'node:assert/strict';
import { DT, DX, NX, NY, Pool } from '../site/freeboard/fluid.js';
import { curtain, observeSweeps } from './transfers.js';

const cells = NX * NY;
const strip = { axis: 'y', line: 48, start: 84, end: 108 };
const near = (a, b) => assert.ok(Math.abs(a - b) < 1e-12, `${a} vs ${b}`);

Deno.test('one litre each way, and each layer picks its own donor', () => {
  for (const sign of [1, -1]) {
    const pool = new Pool();
    pool.sy.fill(sign * 0.192);
    const dye = new Float64Array(2 * cells);
    const half = pool.h[0] * DX * DX * 1000 / 2;
    for (let i = strip.start; i < strip.end; i++) {
      const k = 47 * NX + i;
      dye[k] = 2 * half;
      dye[k + NX] = 5 * half;
      dye[cells + k] = 7 * half;
      dye[cells + k + NX] = 3 * half;
    }
    const cuts = [];
    pool.step(observeSweeps((s) => cuts.push(curtain(s, strip, dye))));
    assert.equal(cuts.length, 2);
    assert.equal(cuts[1], undefined);
    const { upper, lower, counterflow } = cuts[0];
    assert.ok(counterflow);
    near(upper.plus - upper.minus, sign);
    near(lower.plus - lower.minus, -sign);
    near(upper.dyePlus - upper.dyeMinus, sign > 0 ? 2 : -5);
    near(lower.dyePlus - lower.dyeMinus, sign > 0 ? -3 : 7);
    assert.equal(pool.escaped, 0);
  }
});

Deno.test('opposite directions in separate lanes do not imply counterflow at a face', () => {
  const pool = new Pool();
  pool.tick = 1;
  pool.mx.fill(0.192, 0, NX);
  pool.mx.fill(-0.192, NX, 2 * NX);
  let cut;
  pool.step(observeSweeps((s) => {
    if (s.alongX) {
      cut = curtain(s, { axis: 'x', line: 96, start: 0, end: 2 });
      assert.equal(s.mass[NX - 1], 0);
    }
  }));
  assert.equal(cut.counterflow, false);
  for (const layer of [cut.upper, cut.lower]) {
    near(layer.plus, 1 / 24);
    near(layer.minus, 1 / 24);
    assert.ok(!('dyePlus' in layer));
  }
});

Deno.test('a rejected first sweep leaves only the accepted pairs and their original inputs', () => {
  let calls = 0;
  class Counted extends Pool {
    static normalStress(h, m, s) {
      calls++;
      return super.normalStress(h, m, s);
    }
  }
  const pool = new Counted(), bare = new Pool();
  for (const p of [pool, bare]) {
    p.mx.fill(3);
    p.sy.fill(0.192);
  }
  let before = pool.h.slice();
  const times = [], events = [];
  const observer = observeSweeps((s) => {
    events.push(s.alongX ? 'x' : 'y');
    assert.deepEqual(s.h, s.alongX ? pool.stage.h : before);
    assert.deepEqual(s.depth, s.alongX ? pool.h : pool.stage.h);
    assert.equal(s.dt, pool.dt);
    if (events.length === 1) {
      assert.ok(s.dt < DT);
      assert.equal(s.excess[0], -(s.dt / DX) * 0.192);
      assert.equal(s.contrast[cells - 1], 0);
      near(curtain(s, strip).upper.plus, s.dt / DT);
    }
  });
  pool.step({
    ...observer,
    afterTransport(_, dt) {
      events.push('accepted');
      times.push(dt);
    },
    afterMix(p) {
      before = p.h.slice();
    },
  });
  // normalStress is evaluated once per cell per attempted sweep.
  assert.equal(calls, 5 * cells);
  assert.deepEqual(events, ['y', 'x', 'accepted', 'y', 'x', 'accepted']);
  near(times[0] + times[1], DT);
  bare.step();
  for (const key of ['h', 'mx', 'my', 'sx', 'sy', 'escaped', 'cfl']) {
    assert.deepEqual(pool[key], bare[key]);
  }
});

Deno.test('the curtain selects an interior line, valid lanes and a two-layer dose', () => {
  assert.throws(() => observeSweeps(), TypeError);
  const s = { alongX: false };
  for (const bad of [{ line: 0 }, { line: NY }, { axis: 'z' }, { start: 108 }, { end: NX + 1 }]) {
    assert.throws(() => curtain(s, { ...strip, ...bad }), RangeError);
  }
  assert.throws(() => curtain(s, strip, new Float64Array(cells)), RangeError);
});
