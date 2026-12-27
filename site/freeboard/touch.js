// A one-tick comparison. Only the pool computes the effect of the touch.
// The decoder gets heights, one mean component and the stroke calibration.
import { DX, NX, NY } from './fluid.js';
import { fork } from './station.js';
import { contactBlend, tilt } from '../motion.js';
import { distortion, price, radius, recover, signal } from './reading.js';

function requireTest(test, reason) {
  if (!test) {
    throw new RangeError(reason);
  }
}

// All tolerances are absolute. riseError covers the entire sum of six
// readings. Floating-point evaluation does not establish the tolerances.
export function decodeTouch(
  { h, H, m, still, touched, target, gain, ratio, depthError, meanError, riseError },
) {
  requireTest(
    Array.isArray(still) && Array.isArray(touched) && still.length === 3 && touched.length === 3 &&
      [h, H, m, ...still, ...touched, target, gain, ratio, depthError, meanError, riseError].every(
        Number.isFinite,
      ) &&
      depthError >= 0 && meanError >= 0 && riseError >= 0 && h > depthError && H > depthError &&
      gain > 0 && ratio > 0,
    'Invalid measurements or calibration',
  );
  const gap = touched.reduce((sum, y, i) => sum + (y - still[i]), 0);
  const reading = signal(ratio, h, gap), noise = signal(ratio, h, riseError);
  const jump = Math.abs(H - h) + 2 * depthError;
  const eps = distortion(tilt, h, jump, depthError);
  requireTest(eps < 1, 'The possible change in wave speed could hide the response');
  const s = recover(tilt, target, gain, m, reading);
  const error = radius(tilt, gain, eps, noise, reading, meanError);
  const bound = price(meanError, error);
  requireTest([s, error, bound].every(Number.isFinite), 'Unresolved touch');
  return { gap, eps, s, error, low: s - error, high: s + error, bound };
}

// Aim the edge of the ordinary elliptical hand at one cell. All other
// directly touched cells are behind it. Choose a single chord even when
// the requested velocity is zero or out of range, and report the actual
// target. The calibrated decoder also works away from exact balance.
function plan(pool, along, request) {
  const { hand, tickSeconds: dt, time } = pool;
  const speed = Math.min(8, 3.8 * Math.abs(request) / Math.max(0.001, 1.1 / 0.34 - Math.abs(request)));
  const rate = Math.max(0.01, speed), dir = request < 0 ? -1 : 1;
  const shape = hand.footprint(rate);
  const tip = along - shape.reach * Math.sqrt(1 - 0.9 * (DX / shape.radius) ** 2);
  const start = tip - dir * rate * dt / 2, end = tip + dir * rate * dt / 2;
  const ds = Math.abs(end - start), center = start + 0.5 * (end - start);
  requireTest(ds > 1e-9 && ds <= 0.075 && time + dt > time, 'Need one nonzero hand chord');
  const { reach, radius, grip, target } = hand.footprint(ds / Math.max(time + dt - time, 0.00001));
  const offset = (along - center) / reach, f = 1 - offset * offset;
  requireTest(
    offset > 0 && f > 0 && f < (DX / radius) ** 2 && along + DX - center > reach,
    'The tip must touch only the station in its row',
  );
  const gain = hand.strength(ds, grip, f) / (1 + tilt * tilt);
  requireTest(gain > 0, 'No hand reserve');
  return { start, end, target: dir * target, gain };
}

// Read and calibrate before advancing. A strip is named by the station
// behind it, so a second station can supply the comparison in the same tick.
export function prepareTouch(pool, proposed, {
  i = 163,
  j = 48,
  axis = 'y',
  quantum = 1e-13,
  allowance = 1e-14,
} = {}) {
  const x = axis === 'x';
  requireTest(
    (x || axis === 'y') && x === (pool.tick % 2 === 1),
    'The next tick must sweep the measured axis first (even for y, odd for x)',
  );
  requireTest(
    Number.isInteger(i) && Number.isInteger(j) && i >= 2 && i < NX - 2 && j >= 2 && j < NY - 2,
    'Use an interior station with two cells to spare',
  );
  requireTest(
    [proposed, quantum, allowance].every(Number.isFinite) && quantum >= 0 && allowance >= 0,
    'Use a finite proposed contrast and nonnegative sensor tolerances',
  );
  requireTest(
    pool.hand.tilt === tilt &&
      !pool.hand.paths.some((p) => p.start + 1 < p.path.length || p.path[p.start]?.t > pool.time),
    'Finish the current stroke first',
  );

  const n = i + NX * j, next = n + (x ? 1 : NX), side = x ? NX : 1;
  const meter = (v) => quantum ? Math.round(v / quantum) * quantum : v;
  const h = meter(pool.h[n]), H = meter(pool.h[next]);
  const m = meter((x ? pool.mx : pool.my)[n] / pool.h[n]);
  const { start, end, target, gain } = plan(pool, ((x ? i : j) + 0.5) * DX, contactBlend(tilt, m, proposed));
  const fixed = ((x ? j : i) + 0.5) * DX;
  const limit = (x ? NX : NY) * DX;
  requireTest(
    Math.min(start, end) > 0 && Math.max(start, end) < limit,
    'The stroke must fit inside the pool',
  );

  function feed(p) {
    p.hand.feed(p.time, x ? start : fixed, x ? fixed : start, true);
    p.hand.feed(p.time + p.tickSeconds, x ? end : fixed, x ? fixed : end);
  }
  function strip(p, station = n) {
    requireTest(
      !p.hand.clipped && p.dt === p.tickSeconds,
      'The stroke clipped or the tick subdivided. No reading from this trial',
    );
    const forward = station + (x ? 1 : NX);
    return [forward - side, forward, forward + side].map((k) => meter(p.h[k]));
  }
  function report(still, touched) {
    const tolerance = quantum / 2 + allowance;
    const record = {
      h,
      H,
      m,
      still,
      touched,
      target,
      gain,
      ratio: pool.tickSeconds / DX,
      depthError: tolerance,
      meanError: tolerance,
      riseError: 6 * tolerance,
    };
    const result = decodeTouch(record);
    const miss = Math.abs(proposed - result.s);
    return {
      record,
      ...result,
      missLow: Math.max(0, miss - result.error),
      missHigh: miss + result.error,
      proposedBound: price(tolerance, miss + result.error),
    };
  }
  return { feed, strip, report };
}

// The original two-copy experiment leaves the source pool alone.
export function touch(pool, proposed, options) {
  const test = prepareTouch(pool, proposed, options);
  const still = fork(pool), touched = fork(pool);
  test.feed(touched);
  still.step();
  touched.step();
  return test.report(test.strip(still), test.strip(touched));
}
