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
    [0.2361877380848156, 0.1936450560532316, 3.6862226991691376, 0.5024766414410755],
    [-0.0782736091211646, -0.25466934705694344, 5.8705321661794425, 1.8044055531040855],
    [-0.707194810608744, -1.1958575560379252, 5.960218675493914, 2.753543927410712],
    [0.7519946312807422, -0.45004806483588344, 7.934750349784393, -2.751793292030091],
  ],
  [
    [0.2510147022561086, 0.8135223367652611, 3.653089875613212, -0.040091167905032636],
    [-0.6829157159404197, -0.05659308125016474, 7.267274430978383, 1.5847581363681036],
    [0.6498162753556421, 0.02780708230564206, 8.579386092149074, 2.3090993194083778],
    [-0.612226439540719, -0.31328314475311403, 6.329887516776369, -1.4310389878184266],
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
