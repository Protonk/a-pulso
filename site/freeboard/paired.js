// Two translated patches in one pool. Only the preparation knows why
// the second strip is a control. The decoder receives ordinary readings.
import { Pool, NX, DX, DT, G, mixing } from './fluid.js';
import { tilt, fast, clock } from '../motion.js';
import { prepareTouch } from './touch.js';

export function paired() {
  const pool = new Pool(), i = 91, j = 49, n = i + NX * j;
  const control = n + 48;
  const meter = v => Math.round(v / 1e-13) * 1e-13;
  const slope = () => (meter(pool.h[n + NX]) - meter(pool.h[n - NX])) / (2 * DX);

  // Each chord has radius < 18 cells. Six ticks can carry information
  // another six columns. The two 5 × 3 stencils see only their own chord.
  for (const [slot, x] of [4.75, 7.25].entries()) {
    pool.hand.feed(0, x, 2.7, true, slot);
    pool.hand.feed(5 * DT + DT, x, 2.625, false, slot);
  }
  let r = 0;
  for (let t = 0; t < 6; t++) {
    const before = slope();
    pool.step();
    // Cumulative charges bound the reserve used even inside a chord.
    // Both contacts must see the untapered hand throughout preparation.
    if (pool.dt !== DT || pool.hand.clipped || pool.hand.totalImpulse >= 6.5 - 2.3 ||
        pool.hand.totalSupplied >= 3.3 - 1.3) {
      throw new RangeError('Paired preparation subdivided, clipped or tapered');
    }
    r = fast(clock(mixing, DT, meter(pool.h[n]))) * (r + tilt * G * DT * (before + slope()) / 2);
  }
  const proposed = r + tilt * meter(pool.my[n] / pool.h[n]);
  const test = prepareTouch(pool, proposed, { i, j });
  test.feed(pool);
  pool.step();
  return { pool, proposed, ...test.report(test.strip(pool, control), test.strip(pool)) };
}
