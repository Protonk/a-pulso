// A numerical pair for the passive observer. Both runs begin at rest and
// take stroke A. Two pairs of fresh contacts differ in ticks 127 and 128.
// Each entry gives the x,y offsets of a chord midpoint from the station
// in metres, speed in m/s and heading in radians.
import { DT, DX, G, mixingAt, NX, Pool } from './fluid.js';
import { clock, fast, tilt } from '../motion.js';
import { fork } from './station.js';

const locationOfPair = { i: 96, j: 32, axis: 'y' };
const chords = [
  [
    [0.23702759220121758, 0.23103621761095242, 3.764368050864085, 0.4818428698515027],
    [-0.069838491975217, -0.16566965812329837, 5.844071470028474, 1.7694178477811897],
    [-0.6675944314972388, -1.1780037514727606, 5.828000682336386, 2.7723190030359706],
    [0.7441308479450002, -0.4680799889663924, 7.414117944771349, -2.785141916880614],
  ],
  [
    [0.25673810510645867, 0.8356807640171161, 3.8063693417852558, -0.008137896587538385],
    [-0.7163491954014092, 0.002888003614453426, 7.77603603337245, 1.576673982182563],
    [0.6167852218530471, -0.018108775340808174, 8.341776786231057, 2.2894597956078586],
    [-0.5898227953984656, -0.3623794049501585, 6.476844685267437, -1.4085535465168546],
  ],
];

export function matched(quantum = 1e-13) {
  if (!(Number.isFinite(quantum) && quantum > 0)) {
    throw new RangeError('Use a positive sensor spacing');
  }
  const meter = (v) => Math.round(v / quantum) * quantum;
  const { i, j } = locationOfPair, n = i + NX * j;
  const x = (i + 0.5) * DX, y = (j + 0.5) * DX;
  return chords.map((pair) => {
    const pool = new Pool(), history = [];
    pool.hand.feed(0, 5, 4, true);
    pool.hand.feed(0.32, 5, 1);
    function read({ h, mx, my }) {
      return [h[n], h[n - NX], h[n + NX], h[n + NX - 1], h[n + NX + 1], mx[n] / h[n], my[n] / h[n]].map(
        meter,
      );
    }
    history.push(read(pool));
    let r = 0;
    for (let tick = 0; tick < 128; tick++) {
      if (tick >= 126) {
        for (let slot = 0; slot < 2; slot++) {
          const [a, b, speed, angle] = pair[2 * (tick - 126) + slot];
          const u = DT * speed * Math.cos(angle) / 2, v = DT * speed * Math.sin(angle) / 2;
          pool.hand.feed(pool.time, x + a - u, y + b - v, true, slot);
          pool.hand.feed(pool.time + DT, x + a + u, y + b + v, false, slot);
        }
      }
      pool.step();
      const before = history[tick], now = read(pool);
      history.push(now);
      const gradient = (before[2] - before[1] + now[2] - now[1]) / (4 * DX);
      r = fast(clock(mixingAt(n), DT, now[0])) * (r + tilt * G * DT * gradient);
    }
    const meanY = history.at(-1)[6];
    const proposed = r + tilt * meanY;
    // The extra passive tick is a control. It never enters the estimate.
    const control = fork(pool);
    control.step();
    return { pool, history, waiting: read(control), proposed, options: { ...locationOfPair, quantum } };
  });
}
