import { DT, DX, NX, NY, Pool } from './fluid.js';
import { REST } from './dimensions.js';
import { amplitudes, collisionShift, contrastSquare, meanSquare } from './reading.js';
import { strip } from './strip.js';

// Change just the normal stresses. The shared pressure, speed rule,
// tangential donors, vertical exchange, mixing and spill stay in Pool.
class Fitted extends Pool {
  stresses = { mean: new Float64Array(NX * NY), contrast: new Float64Array(NX * NY) };
  profileStress(grid, alongX) {
    const m = alongX ? grid.mx : grid.my, s = alongX ? grid.sx : grid.sy;
    const { mean, contrast } = this.stresses;
    for (let k = 0; k < grid.h.length; k++) {
      const h = grid.h[k];
      const { a, b } = amplitudes(m[k] / h, s[k] / h);
      mean[k] = h * meanSquare(a, b);
      contrast[k] = h * contrastSquare(a, b);
    }
    return this.stresses;
  }
}

const dt = DT / 2, ticks = 8;
const centre = NX * (NY / 2) + NX / 2;

// Express the fitted stresses in the strip's separate slab coordinates.
function twoSlabs({ h, u }) {
  const { a, b } = amplitudes((u[0] + u[1]) / 2, (u[0] - u[1]) / 2);
  const q = meanSquare(a, b), r = contrastSquare(a, b);
  return [h * (q + r), h * (q - r)];
}

// The y sweep comes first on tick zero. Repeat each of the three cells
// across the pool, so the transverse sweep leaves our probe alone.
function collision(Model) {
  const pool = new Model(undefined, dt);
  for (const side of [-1, 1]) {
    const offset = (NY / 2 + side) * NX;
    pool.my.fill(-side * REST / 2, offset, offset + NX);
    pool.sy.fill(REST / 2, offset, offset + NX);
  }
  const history = [];
  for (let i = 0; i < ticks; i++) {
    let first;
    pool.step({
      afterTransport(p, elapsed) {
        if (elapsed !== dt) {
          throw new Error('Expected one accepted step per tick');
        }
        first = p.my[centre];
      },
    });
    history.push({ first, mixed: pool.my[centre] });
  }
  return history;
}

function prepare(left, right, q) {
  function change({ a, b }, t) {
    return { a, b: b + 3 * t, c: 5 * t };
  }
  const l = change(left, q), r = change(right, -q);
  const square = ({ a, b, c }) => meanSquare(a, b) + c * c / 2;
  return {
    left: l,
    right: r,
    squares: [square(l), square(r)],
    predicted: dt / DX * REST / 2 * (square(l) - square(r)),
  };
}

// Equal face speeds isolate the squared velocities on the first sweep.
// Also let each face set its own damping from all its slab velocities.
export function stress() {
  const left = amplitudes(0.5, 0.5), right = amplitudes(-0.5, 0.5);
  const shift = collisionShift(left.b, right.b);
  const fitted = prepare(left, right, 0), shifted = prepare(left, right, shift);
  const common = 6;
  const refine = (profiles) =>
    [2, 4, 8, 16, 32, 64, 128].map((n) => ({
      n,
      fixed: strip(n, profiles, dt, ticks, common),
      local: strip(n, profiles, dt, ticks),
    }));
  return {
    dt,
    ticks,
    common,
    shift,
    slabs: collision(Pool),
    profile: collision(Fitted),
    refit: {
      fixed: strip(2, fitted, dt, ticks, common, twoSlabs),
      local: strip(2, fitted, dt, ticks, undefined, twoSlabs),
    },
    fitted: { ...fitted, runs: refine(fitted) },
    shifted: { ...shifted, runs: refine(shifted) },
  };
}

// Same two gestures, with the hand interacting with each new current.
stress.returnStroke = function (delay = 1.35, divisor = 1) {
  if (!Number.isFinite(delay) || delay < 0.32 || delay > 3 || ![1, 2, 4].includes(divisor)) {
    throw new RangeError('Choose a delay from 0.32 to 3 seconds and a tick divisor of 1, 2 or 4');
  }
  function run(Model) {
    const pool = new Model(undefined, DT / divisor);
    for (const [start, y, end] of [[0, 4, 1], [delay, 1, 4]]) {
      pool.hand.feed(start, 5, y, true);
      pool.hand.feed(start + 0.32, 5, end);
    }
    let cfl = 0;
    for (let i = 0; i < 420 * divisor; i++) {
      pool.step();
      cfl = Math.max(cfl, pool.cfl);
    }
    const { mass, escaped, low, energy } = pool.inspect();
    return { litres: 1000 * escaped, cfl, low, energy, balance: mass + escaped - REST * DX * DX * NX * NY };
  }
  return { delay, divisor, slabs: run(Pool), profile: run(Fitted) };
};
