import { DT, NX, Pool } from './fluid.js';
import { station } from './station.js';

// One current, two ends. The distance counts columns to the first
// still cell beyond each end. Changing it moves only the stations.
export function arrival(distance = 12) {
  if (!Number.isInteger(distance) || distance < 1 || distance > 31) {
    throw new RangeError('Choose a distance from 1 to 31 cells');
  }
  return run(distance, DT, distance + 1);
}

// Keep the stations fixed. Compare the first nonzero sample with
// the first sample whose magnitude reaches one millimetre per second.
arrival.clocks = function () {
  return [1, 2, 4, 8].map((divisor) => {
    const dt = DT / divisor;
    const { history } = run(12, dt, Math.round(0.5 / dt));
    const first = history.find((row) => row.left !== 0);
    const threshold = history.find((row) => Math.abs(row.left) >= 0.001);
    return {
      dt,
      firstTick: first?.tick ?? null,
      firstSeconds: first ? first.tick * dt : null,
      firstY: first?.left ?? null,
      thresholdSeconds: threshold ? threshold.tick * dt : null,
      finalY: history.at(-1).left,
    };
  });
};

function run(distance, tickSeconds, ticks) {
  const pool = new Pool(undefined, tickSeconds);
  const start = 47 * NX + 64;
  pool.mx.fill(0.4 * pool.h[start], start, start + 64);

  const i = 63 + distance;
  const left = station(i, 48), right = station(128 - distance, 48), middle = station(95, 48);
  const neighbour = station(i, 47, 'x'), along = station(i, 48, 'x');

  // Depth means in m/s. The three stations read across the current.
  function read() {
    return {
      tick: pool.tick,
      neighbour: neighbour.read(pool).m,
      leftX: along.read(pool).m,
      left: left.read(pool).m,
      right: right.read(pool).m,
      middle: middle.read(pool).m,
    };
  }

  const history = [read()];
  while (pool.tick < ticks) {
    pool.step({
      afterTransport(_, dt) {
        if (dt !== tickSeconds) {
          throw new Error('Counting columns requires one pair of sweeps per tick');
        }
      },
    });
    history.push(read());
  }
  return { pool, history };
}
