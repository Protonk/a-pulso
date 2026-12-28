// A short section through the collision, invariant across the pool.
// Store the averages of n equal slabs and evolve every slab. Distances
// to the ends exceed the number of sweeps. Both ends remain at rest.
import { clock, massFlux, normalFlux, transport } from '../motion.js';
import { DX, G, mixing } from './fluid.js';
import { REST } from './dimensions.js';

const { abs, cos, exp, max, min, PI, sin, sqrt } = Math;

function column(n, profile) {
  const u = new Float64Array(n);
  if (profile) {
    const { a, b, c } = profile;
    const primitive = (x) => a * sin(x) + b / 3 * sin(3 * x) + c / 5 * sin(5 * x);
    const width = PI / (2 * n);
    for (let i = 0; i < n; i++) {
      u[i] = (primitive((i + 1) * width) - primitive(i * width)) / width;
    }
  }
  return { h: REST, u };
}

function speed({ h, u }) {
  return sqrt(G * h) + max(...u.map(abs));
}

// Quantities per slab are multiplied by n throughout the sweep.
function face(left, right, common, audit, fit) {
  const local = max(speed(left), speed(right));
  const a = common ?? local;
  if (a < local || audit.ratio * a > 0.76) {
    throw new Error('Insufficient speed bound or step too large for the strip');
  }
  const h = left.h, H = right.h;
  const q = fit?.(left), Q = fit?.(right);
  const mass = new Float64Array(left.u.length), momentum = new Float64Array(left.u.length);
  for (let j = 0; j < left.u.length; j++) {
    const u = left.u[j], v = right.u[j], m = h * u, M = H * v;
    mass[j] = massFlux(m, M, a, h, H);
    momentum[j] = normalFlux(G, a, h, H, m, M, q ? q[j] : m * u, Q ? Q[j] : M * v);
  }
  return { mass, momentum, speed: a };
}

// Move the old boundaries in depth, then fill each new equal slab
// by overlap. The receiving slab takes each donor's own velocity.
function advance({ h, u }, left, right, audit) {
  const n = u.length, end = new Float64Array(n), v = new Float64Array(n);
  let depth = 0, total = 0;
  for (let j = 0; j < n; j++) {
    const d = transport(h, audit.ratio, left.mass[j], right.mass[j]);
    const m = transport(h * u[j], audit.ratio, left.momentum[j], right.momentum[j]);
    if (!(d > 0)) {
      throw new Error('Dry slab');
    }
    depth += d;
    end[j] = depth;
    v[j] = m / d;
    total += m;
  }
  const width = depth / n;
  let top = 0, donor = 0, received = 0;
  for (let j = 0; j < n; j++) {
    const bottom = j === n - 1 ? depth : (j + 1) * width;
    let m = 0;
    while (top < bottom) {
      const cut = min(end[donor], bottom);
      m += (cut - top) * v[donor];
      top = cut;
      if (cut === end[donor]) {
        donor++;
      }
    }
    u[j] = m / width;
    received += m;
  }
  audit.exchangeError = max(audit.exchangeError, abs(received - total) / n);
  return { h: width, u };
}

// Slab averages of each odd cosine are its midpoint samples times a
// mode-dependent constant. That constant cancels on reconstruction.
// This discrete cosine transform keeps all n modes through the wait.
function mixer(n, dt) {
  const basis = Array.from(
    { length: n },
    (_, j) => Float64Array.from({ length: n }, (_, k) => cos((2 * k + 1) * (j + 0.5) * PI / (2 * n))),
  );
  const amplitudes = new Float64Array(n);
  return ({ h, u }) => {
    const t = clock(mixing, dt, h);
    for (let k = 0; k < n; k++) {
      let sum = 0;
      for (let j = 0; j < n; j++) {
        sum += u[j] * basis[j][k];
      }
      amplitudes[k] = 2 / n * sum * exp(-((2 * k + 1) ** 2) * t);
    }
    for (let j = 0; j < n; j++) {
      let sum = 0;
      for (let k = 0; k < n; k++) {
        sum += amplitudes[k] * basis[j][k];
      }
      u[j] = sum;
    }
  };
}

function momentum({ h, u }) {
  return h * u.reduce((sum, v) => sum + v, 0) / u.length;
}

export function strip(n, profiles, dt, ticks, common, fit) {
  const middle = ticks + 2;
  const cells = Array.from({ length: 2 * middle + 1 }, () => column(n));
  cells[middle - 1] = column(n, profiles.left);
  cells[middle + 1] = column(n, profiles.right);
  const mix = mixer(n, dt);
  const audit = { ratio: dt / DX, exchangeError: 0, waterError: 0, momentumError: 0 };
  const total = () => cells.reduce((sum, cell) => sum + momentum(cell), 0);
  const history = [];
  for (let tick = 0; tick < ticks; tick++) {
    const before = total();
    const faces = cells.slice(1).map((right, i) => face(cells[i], right, common, audit, fit));
    for (let i = 1; i < cells.length - 1; i++) {
      cells[i] = advance(cells[i], faces[i - 1], faces[i], audit);
    }
    audit.waterError = max(audit.waterError, abs(cells.reduce((sum, c) => sum + c.h - REST, 0)));
    audit.momentumError = max(audit.momentumError, abs(total() - before));
    const first = momentum(cells[middle]);
    cells.forEach(mix);
    history.push({
      first,
      mixed: momentum(cells[middle]),
      speedGap: faces[middle - 1].speed - faces[middle].speed,
    });
  }
  return { n, history, ...audit };
}
