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

const dt = DT / 2, ticks = 12, common = 6;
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
    let transport;
    pool.step({
      afterTransport(p, elapsed) {
        if (elapsed !== dt) {
          throw new Error('Expected one accepted step per tick');
        }
        transport = p.my[centre];
      },
    });
    history.push({ transport, mixed: pool.my[centre] });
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

function preparations() {
  const left = amplitudes(0.5, 0.5), right = amplitudes(-0.5, 0.5);
  const shift = collisionShift(left.b, right.b);
  return {
    shift,
    fitted: prepare(left, right, 0),
    halfway: prepare(left, right, shift / 2),
    shifted: prepare(left, right, shift),
  };
}

// Equal face speeds isolate the squared velocities on the first sweep.
// Also let each face set its own damping from all its slab velocities.
export function stress() {
  const { shift, fitted, halfway, shifted } = preparations();
  const refine = (profiles) =>
    [2, 4, 8, 16, 32, 64, 128].map((n) => ({
      n,
      fixed: strip(n, profiles, dt, ticks, { common }),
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
      fixed: strip(2, fitted, dt, ticks, { common, fit: twoSlabs }),
      local: strip(2, fitted, dt, ticks, { fit: twoSlabs }),
    },
    fitted: { ...fitted, runs: refine(fitted) },
    halfway: { ...halfway, runs: refine(halfway) },
    shifted: { ...shifted, runs: refine(shifted) },
  };
}

// Refit the middle once after the first wait. Read all three columns
// after the very next transport, before the second wait.
stress.once = function (view = 'original') {
  if (view !== 'original' && view !== 'reflected') {
    throw new RangeError('Use original or reflected for the collision');
  }
  const { fitted } = preparations();
  const reverse = ({ a, b, c }) => ({ a: -a, b: -b, c: -c });
  const start = view === 'reflected' ? { left: reverse(fitted.right), right: reverse(fitted.left) } : fitted;
  const keep = strip(128, start, dt, 2, { common });
  const edit = strip(128, start, dt, 2, { common, refit: 'once' });
  const gap = (key) => edit.history[1][key] - keep.history[1][key];
  return {
    fitError: edit.fitError,
    predicted: edit.ratio * edit.history[0].change / 2,
    left: gap('left'),
    middle: gap('transport'),
    right: gap('right'),
    afterMixing: gap('mixed'),
  };
};

// Keep the original physical blocks and date. Compare transport alone
// across finer horizontal grids, taking one shorter step per subdivision.
stress.widths = function () {
  const profiles = preparations(), rows = [];
  for (const name of ['fitted', 'halfway', 'shifted']) {
    for (const width of [1, 4, 16, 64]) {
      const run = (speed) => {
        const options = { common: speed, width, viscous: false };
        return strip(64, profiles[name], dt / width, width, options).history.at(-1).transport;
      };
      rows.push({ name, width, fixed: run(common), local: run() });
    }
  }
  return rows;
};

// First strictly positive post-mixing reading, in units of 1/240 s.
// Refit all 64 slabs after each wait to separate discarding the
// profile from transporting only two slabs in the first place.
stress.turns = function (divisor = 1) {
  if (![1, 2, 4].includes(divisor)) {
    throw new RangeError('Choose a tick divisor of 1, 2 or 4');
  }
  const { fitted } = preparations();
  return [common, 9, undefined].map((speed) => {
    function firstPositive(n, options = {}) {
      const run = strip(n, fitted, dt / divisor, ticks * divisor, { common: speed, ...options });
      const i = run.history.findIndex((row) => row.mixed > 0);
      return i === -1 ? null : (i + 1) / divisor;
    }
    return {
      speed: speed ?? 'local',
      two: firstPositive(2, { fit: twoSlabs }),
      refitted: firstPositive(64, { refit: 'all' }),
      kept: firstPositive(64),
    };
  });
};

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
