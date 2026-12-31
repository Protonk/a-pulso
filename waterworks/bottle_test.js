import assert from 'node:assert/strict';
import { DX, NX, NY } from '../site/freeboard/fluid.js';
import { contrast } from './bottle.js';
import { footprint } from './dose.js';
import { prepare, run } from './pool.js';

const cells = NX * NY;
const near = (x, y) => assert.ok(Math.abs(x - y) < 1e-12, `${x} vs ${y}`);
const disk = { x: 191.5 * DX, y: 65.5 * DX, radius: 0.01, layer: 'upper' };
const drop = { ...disk, tick: 72, mg: 1 };
const corner = { x: 0, y: 0, radius: 0.01, layer: 'lower' };

Deno.test('a disk centred on four cells gives each quadrant a quarter', () => {
  for (const radius of [0.01, DX / 2, 0.12, 0.38, 2.4]) {
    const patch = footprint({ ...disk, x: 5, y: 2.5, radius });
    near(patch.fraction, 1);
    const quarters = [0, 0, 0, 0];
    for (const { index, fraction } of patch.cells) {
      assert.ok(index >= 0 && index < cells && fraction > 0);
      const right = index % NX >= 96, below = index >= 48 * NX;
      quarters[Number(right) + 2 * Number(below)] += fraction;
    }
    for (const share of quarters) {
      near(share, 0.25);
    }
    if (radius < DX) {
      assert.equal(patch.cells.length, 4);
    } else {
      const middle = patch.cells.find((cell) => cell.index === 48 * NX + 96);
      near(middle.fraction, DX * DX / (Math.PI * radius * radius));
    }
  }
});

Deno.test('a wall cuts off a circular segment, including for a centre outside the pool', () => {
  // The chord is half a radius from the centre. Subtract its triangle
  // from the 120 degree sector and divide by the full disk area.
  const segment = 1 / 3 - Math.sqrt(3) / (4 * Math.PI);
  for (const radius of [0.01, 0.12, 2.4]) {
    const patch = { ...disk, y: 2.5, radius };
    near(footprint({ ...patch, x: radius / 2 }).fraction, 1 - segment);
    near(footprint({ ...patch, x: -radius / 2 }).fraction, segment);
  }
});

Deno.test('a grazing disk distinguishes a tiny circular segment from a tangent', () => {
  const patch = { ...disk, x: -0.125, y: 2.5, radius: 0.125 };
  assert.equal(footprint(patch).fraction, 0);
  const h = 2 ** -40;
  const sliver = footprint({ ...patch, x: patch.x * (1 - h) });
  // Integrate 2 sqrt(2s - s²) from zero to h, retaining the leading term.
  const leading = 4 * Math.SQRT2 / (3 * Math.PI) * h ** 1.5;
  near(sliver.fraction / leading, 1);
});

Deno.test('three quarters of a corner dose and all of a missed drop stay in the bottle', () => {
  const { water } = prepare({ tick: 0 });
  const doses = [{ ...corner, tick: 0, mg: 4 }, { ...drop, x: -1, tick: 0 }];
  const { dye, balance } = contrast(water, { end: 1, doses });
  assert.equal(balance.offered, 5);
  near(balance.retained, 4);
  near(balance.delivered, 1);
  near(balance.remaining, 1);
  near(dye[cells], 1); // lower half of the first cell
});

Deno.test('a partial pour in split tick 72 enters once before the first sweep', () => {
  const { water } = prepare();
  const pour = { ...disk, from: 72.25 / 120, until: 72.75 / 120, rate: 240 };
  const poured = contrast(water, { end: 73, doses: [pour] });
  assert.equal(poured.steps.length, 2);
  near(poured.balance.delivered, 1);
  const initial = new Float64Array(2 * cells);
  initial[65 * NX + 191] = (pour.until - pour.from) * pour.rate;
  const placed = contrast(water, { end: 73, initial });
  assert.deepEqual(poured.dye, placed.dye);
});

Deno.test('a pause at 74 splits the pour and leaves the drop at 74 for the restart', () => {
  const { water } = prepare();
  const pour = { ...corner, from: 72.5 / 120, until: 74.5 / 120, rate: 120 };
  const doses = [drop, pour, { ...drop, tick: 74, mg: 0.5 }];
  const options = { end: 78, crest: 1.46, doses };
  const whole = contrast(water, options);
  const first = contrast(water, { ...options, budget: 2 });
  assert.equal(first.reached, false);
  assert.equal(first.water.tick, 74);
  near(first.balance.offered, 2.5);
  near(first.balance.delivered, 1.375);
  const last = contrast(first.water, { ...options, initial: first.dye });
  assert.equal(last.reached, true);
  near(last.balance.initial, first.balance.remaining);
  near(last.balance.offered, 1);
  near(last.balance.delivered, 0.625);
  for (const key of ['offered', 'delivered', 'retained', 'escaped']) {
    near(first.balance[key] + last.balance[key], whole.balance[key]);
  }
  assert.deepEqual(last.dye, whole.dye);
  assert.deepEqual(last.water, whole.water);
  assert.deepEqual(first.steps.concat(last.steps), whole.steps);
  assert.deepEqual(first.readings.concat(last.readings), whole.readings);
});

Deno.test('a passive upper drop at (191, 65) preserves every water step through tick 180', () => {
  const { water } = prepare();
  const options = { end: 180, crest: 1.46 };
  const bare = run(water, options);
  const marked = contrast(water, { ...options, doses: [drop] });
  assert.equal(marked.reached, true);
  assert.deepEqual(marked.steps, bare.steps);
  assert.deepEqual(marked.water, bare.water);
  const { balance, dye, mixing, readings } = marked;
  const recovered = readings.flatMap((r) => r.sends).reduce((sum, s) => sum + s.mg, 0);
  near(recovered, 0.0016742769162933007);
  near(balance.escaped, recovered);
  near(balance.remaining + recovered, 1);
  near(balance.residual, 0);
  assert.ok(dye.every((mg) => mg >= 0));
  assert.ok(mixing.horizontal > 0 && mixing.exchange > 0 && mixing.refill > 0);
});

Deno.test('the gate compares strictly and its pending decision survives a pause', () => {
  const { water } = prepare({ tick: 0 });
  const doses = [{ ...drop, tick: 0, x: 85.5 * DX, y: DX / 2, mg: DX * DX * 500 * 1.12 }];
  const gate = { face: 85, above: 1, open: 1 };
  const equal = contrast(water, { doses, gate, end: 1 });
  assert.equal(equal.readings[0].concentration, 1);
  assert.equal(equal.nextCrest, Infinity);
  const options = { doses, gate: { ...gate, above: 1 - Number.EPSILON / 2 }, end: 2 };
  const whole = contrast(water, options);
  const first = contrast(water, { ...options, budget: 1 });
  assert.equal(first.nextCrest, 1);
  assert.equal(first.water.escaped, 0);
  const last = contrast(first.water, { ...options, initial: first.dye, nextCrest: first.nextCrest });
  assert.ok(last.water.escaped > 0);
  assert.deepEqual(last.water, whole.water);
  assert.deepEqual(last.dye, whole.dye);
});

Deno.test('reject ambiguous or invalid doses, initial masses and gate rules', () => {
  const { water } = prepare({ tick: 0 });
  const reject = (options) => assert.throws(() => contrast(water, { end: 1, ...options }), RangeError);
  for (
    const change of [
      { x: NaN },
      { y: Infinity },
      { radius: 0 },
      { layer: 'middle' },
      { tick: -1 },
      { tick: 0.5 },
      { mg: -1 },
      { mg: NaN },
      { rate: 1 },
    ]
  ) {
    reject({ doses: [{ ...drop, ...change }] });
  }
  const pour = { ...disk, from: 0, until: 1, rate: 1 };
  for (const change of [{ from: -1 }, { until: 0 }, { rate: -1 }, { rate: Infinity }, { mg: 1 }]) {
    reject({ doses: [{ ...pour, ...change }] });
  }
  reject({ initial: new Float64Array(cells) });
  reject({ initial: new Float64Array(2 * cells).fill(-1) });
  const gate = { face: 85, above: 0, open: 1 };
  for (const change of [{ face: -1 }, { face: 576 }, { face: 0.5 }, { above: -1 }, { open: Infinity }]) {
    reject({ gate: { ...gate, ...change } });
  }
  reject({ nextCrest: 1 });
  reject({ gate, nextCrest: 1.05 });
  reject({ gate, nextCrest: NaN, budget: 0 });
  reject({ curtain: { axis: 'x', line: NX }, budget: 0 });
  reject({ gate, settings: [{ time: 0, crest: 1 }] });
});
