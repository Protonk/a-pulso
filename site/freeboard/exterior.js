import { DX, Hand, NX, NY } from './fluid.js';
import { fork } from './station.js';

const momenta = ['mx', 'my', 'sx', 'sy'];

// From a released pool, compare a second stroke with the same delivered
// impulses in a pool whose exterior is reset after each tick. The reference
// follows the first stroke alone. Distances are in metres and times in seconds.
export function exterior(pool, {
  i = 163,
  j = 48,
  radius = 1,
  delay = 0,
  length = 0.24,
  duration = 0.2,
} = {}) {
  if (!Number.isInteger(i) || i < 0 || i >= NX || !Number.isInteger(j) || j < 0 || j >= NY) {
    throw new RangeError('Choose a cell inside the pool');
  }
  if (![radius, delay, length, duration].every(Number.isFinite) || radius < 0 || delay < 0 || duration <= 0) {
    throw new RangeError(
      'Use a nonnegative radius and delay, a finite stroke length and a positive duration',
    );
  }
  if (pool.hand.paths.some((p) => p.start + 1 < p.path.length)) {
    throw new Error('Finish the previous stroke before branching');
  }

  const live = fork(pool), baseline = fork(pool), clamped = fork(pool);
  baseline.hand = new Hand();
  clamped.hand = new Hand();
  const x = (i + 0.5) * DX, y = (j + 0.5) * DX;
  live.hand.feed(pool.time, x, y - length / 2, true);
  live.hand.feed(pool.time + duration, x, y + length / 2);

  const distance = new Float64Array(pool.h.length);
  const outside = [];
  for (let k = 0; k < distance.length; k++) {
    distance[k] = DX * Math.hypot(k % NX - i, Math.floor(k / NX) - j);
    if (distance[k] > radius) {
      outside.push(k);
    }
  }
  const start = pool.tick + Math.round(delay / pool.tickSeconds);
  const before = momenta.map((key) => ({ key, old: new Float64Array(pool.h.length) }));
  let reach = 0;
  const replay = {
    afterHand() {
      // Copy the actual momentum changes. Repeating the path would give
      // a different impulse as soon as the two local currents differed.
      for (const { key, old } of before) {
        const field = live[key];
        for (let k = 0; k < field.length; k++) {
          const change = field[k] - old[k];
          if (change === 0) {
            continue;
          }
          clamped[key][k] += change;
          reach = Math.max(reach, distance[k]);
        }
      }
    },
  };
  function step() {
    for (const { key, old } of before) {
      old.set(live[key]);
    }
    live.step(replay);
    baseline.step();
    clamped.step();
    if (clamped.tick <= start) {
      return;
    }
    // This programmed replacement can add or remove water and momentum.
    // The pool's spill counter measures only discharge across its walls.
    for (const key of ['h', ...momenta]) {
      const field = clamped[key], reference = baseline[key];
      for (const k of outside) {
        field[k] = reference[k];
      }
    }
  }
  return {
    live,
    baseline,
    clamped,
    step,
    get reach() {
      return reach;
    },
  };
}
