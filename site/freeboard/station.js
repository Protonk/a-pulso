import { DX, G, mixing, mixingAt, NX, NY, Pool } from './fluid.js';
import {
  clock,
  crossWeight,
  fast,
  meanStep,
  middle,
  shearStep,
  slow,
  surfaceVelocity,
  tilt,
} from '../motion.js';
import { amplitudes, contrastPrice, remaining } from './reading.js';

// A branch owns its contacts, reserves and sweep parity. The scratch stage
// is overwritten on the next sweep. Droplets outside the rim never feed back.
export function fork(source) {
  const p = new Pool(source.crest, source.tickSeconds);
  for (const key of ['h', 'mx', 'my', 'sx', 'sy', 'boundary']) {
    p[key].set(source[key]);
  }
  for (const key of ['tick', 'speed', 'dt', 'cfl', 'flux', 'escaped']) {
    p[key] = source[key];
  }
  const paths = p.hand.paths.map((path, i) => {
    const from = source.hand.paths[i];
    return Object.assign(path, from, { path: from.path.map((event) => ({ ...event })) });
  });
  Object.assign(p.hand, source.hand, { paths });
  return p;
}

function finite(x) {
  if (!Number.isFinite(x)) {
    throw new RangeError('Expected a finite measurement');
  }
  return x;
}

function tau(dt, h, rate = mixing) {
  if (finite(h) <= 0 || finite(dt) < 0 || finite(rate) < 0) {
    throw new RangeError('Expected positive depth and nonnegative time and mixing rate');
  }
  return finite(clock(rate, dt, h));
}

function column(m, s) {
  const { a, b } = amplitudes(finite(m), finite(s));
  const F = finite(remaining(a, b));
  return { m, s, a, b, r: s - tilt * m, surface: surfaceVelocity(m, s), F, G: Math.exp(-F) };
}

// A scalar periodic shear. No depth or free surface evolves during a coast.
export function step({ m, s }, t) {
  if (finite(t) < 0) {
    throw new RangeError('Negative local clock');
  }
  const a = slow(t), b = fast(t), c = middle(a, b), d = crossWeight(a, b);
  return column(meanStep(c, d, m, s), shearStep(c, d, m, s));
}

export function coast(sample, seconds) {
  return step(sample, tau(seconds, sample.h, sample.mixing));
}

// Events contain signed changes in velocities, never target values. The
// discount is accumulated afresh from this start, even for a reused tape.
export function play({ m, s }, events) {
  let p = column(m, s), time = 0, action = 0, cost = 0, raw = 0;
  for (const { dm, ds, t } of events) {
    const { a, b } = amplitudes(finite(dm), finite(ds));
    const price = 3 * (Math.abs(a) + Math.abs(b) / 3);
    raw += price;
    cost += Math.exp(-action) * price;
    const kicked = column(p.m + dm, p.s + ds);
    p = step(kicked, t);
    action += kicked.F - p.F;
    time += t;
  }
  // Each nonnegative coast is attained in this family (Station.extend).
  // Invalid numerical data throw before a reading can be returned.
  return {
    ...p,
    clock: finite(time),
    action: finite(action),
    cost: finite(cost),
    raw: finite(raw),
    Q: Math.exp(-action) * p.G,
  };
}

// Specify the cell by zero-based grid indices, without interpolation.
export function station(i = 163, j = 48, axis = 'y') {
  if (!Number.isInteger(i) || i < 0 || i >= NX || !Number.isInteger(j) || j < 0 || j >= NY) {
    throw new RangeError('Choose a cell inside the pool');
  }
  if (axis !== 'x' && axis !== 'y') {
    throw new RangeError('Choose the x or y component');
  }
  const k = i + j * NX;
  const rate = mixingAt(k);
  const mean = 'm' + axis, shear = 's' + axis;
  const stride = axis === 'y' ? NX : 1;
  const coordinate = axis === 'y' ? j : i;
  const last = (axis === 'y' ? NY : NX) - 1;
  const left = coordinate > 0 ? k - stride : k;
  const right = coordinate < last ? k + stride : k;
  const heightSlope = (p) => (p.h[right] - p.h[left]) / (2 * DX);

  function read(p) {
    const h = finite(p.h[k]);
    if (h <= 0) {
      throw new RangeError('No wet column at the station');
    }
    return { h, mixing: rate, ...column(p[mean][k] / h, p[shear][k] / h) };
  }

  // Advance this branch. Give each hand and transport increment a zero
  // clock. The spill (possibly zero) precedes the only coast in a substep.
  function record(pool, ticks) {
    if (!Number.isSafeInteger(ticks) || ticks < 0) {
      throw new RangeError('Expected a nonnegative tick count');
    }
    const events = [], pressure = [], initial = read(pool), start = pool.tick, dt = pool.tickSeconds;
    let current = initial, predicted = initial.r, error = 0, signal = 0;
    function change(kind, p, t = 0) {
      const q = read(p);
      events.push({ kind, dm: q.m - current.m, ds: q.s - current.s, t });
      current = q;
    }
    const observer = {
      afterHand(p) {
        change('hand', p);
      },
      afterTransport(p) {
        change('transport', p);
      },
      afterSpill(p, seconds) {
        change('spill', p, tau(seconds, p.h[k], rate));
      },
      afterMix(p) {
        current = read(p);
      },
    };
    for (let n = 0; n < ticks; n++) {
      const before = heightSlope(pool);
      pool.step(observer);
      // Competing prediction. After initialization this uses heights alone,
      // once per tick, even if the solver needed several substeps.
      const gradient = 0.5 * (before + heightSlope(pool));
      const dm = -G * dt * gradient, t = tau(dt, current.h, rate);
      pressure.push({ kind: 'slope', dm, ds: 0, t });
      predicted = fast(t) * (predicted - tilt * dm);
      error += (predicted - current.r) ** 2;
      signal += current.r ** 2;
    }
    // Use the endpoint mean only after the height prediction. Pricing the
    // substitution requires a reference measurement of the actual residual.
    const estimate = column(current.m, predicted + tilt * current.m);
    const slope = {
      events: pressure,
      predicted,
      estimate,
      bound: contrastPrice(current.r - predicted),
      relativeError: signal ? Math.sqrt(error / signal) : null,
    };
    return { i, j, axis, start, ticks, dt, initial, final: current, events, slope };
  }

  // Counterfactual edit. Change just this contrast component inside the
  // disk, preserving depth, both means and the two-layer kinetic energy.
  function flip(pool, radius = 1) {
    if (finite(radius) < 0) {
      throw new RangeError('Use a nonnegative radius in metres');
    }
    const q = fork(pool);
    for (let n = 0; n < q.h.length; n++) {
      if (DX * Math.hypot(n % NX - i, Math.floor(n / NX) - j) <= radius) {
        q[shear][n] *= -1;
      }
    }
    return q;
  }
  return { i, j, axis, read, record, flip };
}
