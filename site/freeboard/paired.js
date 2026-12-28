// Two translated patches in one pool. Only the preparation knows why
// the second strip is a control. The decoder receives ordinary readings.
import {
  DT,
  DX,
  G,
  IMPULSE_LIMIT,
  IMPULSE_TAPER,
  mixingAt,
  NX,
  NY,
  Pool,
  WORK_LIMIT,
  WORK_TAPER,
} from './fluid.js';
import { clock, fast, tilt } from '../motion.js';
import { prepareTouch } from './touch.js';

export function paired({ x = 4.75, endY = 2.625 } = {}) {
  const pool = new Pool(), i = 91, j = 49, n = i + NX * j;
  const columns = 48, control = n + columns, other = x + columns * DX;
  const meter = (v) => Math.round(v / 1e-13) * 1e-13;
  const slope = () => (meter(pool.h[n + NX]) - meter(pool.h[n - NX])) / (2 * DX);

  // In six unsplit ticks the 5 × 3 stencil may depend on 17 × 15 cells.
  // A vertical chord must miss the entire other rectangle. The ordinary
  // hand's radius is nondecreasing in speed. Allow for interpolation noise.
  const startY = 2.7, duration = 5 * DT + DT;
  if (
    !Number.isFinite(x) || !Number.isFinite(endY) ||
    !(x >= 0 && other <= NX * DX && endY >= 0 && endY <= NY * DX)
  ) {
    throw new RangeError('Keep both chords in the pool');
  }
  const speed = Math.abs(endY - startY) / duration;
  const radius = pool.hand.footprint(speed + 1e-9).radius;
  for (let col = i - 8; col <= i + 8; col++) {
    const here = (col + 0.5) * DX, there = (col + columns + 0.5) * DX;
    if (
      Math.min(Math.abs(there - x), Math.abs(here - other)) <= radius ||
      here - x !== there - other
    ) {
      throw new RangeError('The strokes must give separate, translated preparations');
    }
  }
  for (const [slot, centre] of [x, other].entries()) {
    pool.hand.feed(0, centre, startY, true, slot);
    pool.hand.feed(duration, centre, endY, false, slot);
  }
  let r = 0;
  for (let t = 0; t < 6; t++) {
    const before = slope();
    pool.step();
    // Cumulative charges bound the reserve used even inside a chord.
    // Both contacts must see the untapered hand throughout preparation.
    if (
      pool.dt !== DT || pool.hand.clipped || pool.hand.totalImpulse >= IMPULSE_LIMIT - IMPULSE_TAPER ||
      pool.hand.totalSupplied >= WORK_LIMIT - WORK_TAPER
    ) {
      throw new RangeError('Paired preparation subdivided, clipped or tapered');
    }
    r = fast(clock(mixingAt(n), DT, meter(pool.h[n]))) * (r + tilt * G * DT * (before + slope()) / 2);
  }
  const proposed = r + tilt * meter(pool.my[n] / pool.h[n]);
  const test = prepareTouch(pool, proposed, { i, j });
  test.feed(pool);
  pool.step();
  return {
    pool,
    proposed,
    asOfTick: 6,
    receivedTick: pool.tick,
    ...test.report(test.strip(pool, control), test.strip(pool)),
  };
}
