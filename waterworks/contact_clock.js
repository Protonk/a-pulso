// Run with deno run waterworks/contact_clock.js. The hand and axle see
// their own water once per 120 Hz contact tick. Give the water more ticks
// between visits, keeping the path, reserve clock and motor commands fixed.
import { DT, Hand, Pool } from '../site/freeboard/fluid.js';
import { makeHoop } from '../site/freeboard/hoop.js';
import { CornerPool, FittedPool, JointPool } from './joint.js';

export function contactClock(Model, { subdivisions = 1, ticks = 180 } = {}) {
  if (
    !Number.isSafeInteger(ticks) || ticks < 0 || !Number.isSafeInteger(subdivisions) ||
    subdivisions < 1 || !Number.isSafeInteger(ticks * subdivisions)
  ) {
    throw new RangeError('Choose whole contact ticks and positive water subdivisions');
  }
  const pool = new Model(undefined, DT / subdivisions);
  const initial = pool.inspect().mass;
  // The pool's built-in hand stays empty. Both active contacts read and
  // write the original five arrays, using the longer contact interval.
  const { h, mx, my, sx, sy } = pool;
  const contact = { h, mx, my, sx, sy, tickSeconds: DT };
  const hand = new Hand(), hoop = makeHoop({ x: 7.9, y: 2.9, inertia: 1.6 });
  hand.feed(0, 6.8, 1.8, true);
  hand.feed(0.45, 9.5, 4.5);
  hand.feed(0.7, 9.5, 4.5, true);
  hand.feed(0.95, 8.1, 4.7);

  let steps = 0, first = null, remaining = 0, maxCfl = 0;
  const clock = {
    afterSpill(p, dt) {
      steps++;
      remaining -= dt;
      if (first === null && p.escaped > 0) {
        first = (p.tick + 1) * p.tickSeconds - remaining;
      }
    },
  };
  for (let tick = 0; tick < ticks; tick++) {
    if (tick === 90) {
      hoop.free();
    }
    if (tick >= 60) {
      hoop.couple(contact);
    }
    hand.apply(contact, tick * DT + DT);
    // Ordinary sweep order alternates on the water clock. Each solver
    // can still subdivide a water tick for stability. Count accepted steps.
    for (let j = 0; j < subdivisions; j++) {
      remaining = pool.tickSeconds;
      pool.step(clock);
      maxCfl = Math.max(maxCfl, pool.cfl);
    }
  }

  const { mass, escaped, energy } = pool.inspect();
  const residual = mass + escaped - initial;
  if (!(Number.isFinite(energy) && Math.abs(residual) < 1e-10 * initial)) {
    throw new Error('Invalid water or volume balance');
  }
  const summary = {
    solver: Model.name,
    contactHz: 1 / DT,
    waterHz: subdivisions / DT,
    seconds: pool.time,
    steps,
    maxCfl,
    first,
    litres: 1000 * escaped,
    residual,
    energy,
    handWork: hand.work,
    hoopWork: hoop.read().waterWork,
  };
  return { pool, hand, hoop, summary };
}

if (import.meta.main) {
  for (const subdivisions of [1, 2, 4, 8]) {
    for (const Model of [Pool, JointPool, FittedPool, CornerPool]) {
      const { summary } = contactClock(Model, { subdivisions });
      console.log(JSON.stringify(summary));
    }
  }
}
