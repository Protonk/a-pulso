// Two adjacent currents and two prescribed paths between their surface
// samples. Neither probe pushes the water or follows a material particle.
import { clock, fast, slow, surfaceVelocity } from '../motion.js';
import { REST } from './dimensions.js';
import { DT, DX, mixing, NX, Pool } from './fluid.js';

const gap = 12, finish = 6 * gap, x = 95.5 * DX;
const elapsed = (tick) => clock(mixing, DT * tick, REST);
const change = (t) => 1 - fast(t) / slow(t);
const span = change(elapsed(finish));
const position = (tick) => change(elapsed(tick)) / span;

// Give the row surface velocity slow(t) * (start + slope * z).
// Column.moments_eq converts the two cosine amplitudes into pool data.
function launch(pool, row, start, slope) {
  const b = -slope / span, a = start - b;
  const first = 2 * a / Math.PI, third = 2 * b / (3 * Math.PI);
  const m = first - third;
  const s = (Math.SQRT2 - 1) * first + (Math.SQRT2 + 1) * third;
  pool.mx.fill(m * REST, row * NX, (row + 1) * NX);
  pool.sx.fill(s * REST, row * NX, (row + 1) * NX);
}

function velocity(pool, fraction) {
  const y = (47.5 + fraction) * DX;
  const depth = pool.sample(pool.h, x, y);
  return surfaceVelocity(pool.sample(pool.mx, x, y) / depth, pool.sample(pool.sx, x, y) / depth);
}

export function crossing(shift = 0) {
  if (!Number.isFinite(shift) || shift < 0 || shift > 0.25) {
    throw new RangeError('Shift must be between 0 and 0.25 m/s');
  }
  const pool = new Pool();
  launch(pool, 47, 0.06, -0.24 + shift);
  launch(pool, 48, 0.12 - shift, 0.08);

  const speeds = [], control = [];
  for (;;) {
    const z = position(pool.tick);
    speeds.push(Math.abs(velocity(pool, z ** 2 / (1 + z ** 2))));
    control.push(Math.abs(velocity(pool, z / (1 + z))));
    if (pool.tick === finish) {
      break;
    }
    for (let tick = 0; tick < gap; tick++) {
      pool.step();
    }
  }
  return { speeds, control, product: velocity(pool, 0) * velocity(pool, 1) };
}

// Interpolate the signed samples at alternate dates. Return the four
// coefficients in order of increasing power of z.
function cubic(nodes, values, signs) {
  const coefficients = [0, 0, 0, 0];
  for (const i of [0, 2, 4, 6]) {
    const sign = i && (signs & (1 << (i / 2 - 1))) ? -1 : 1;
    let basis = [sign * values[i]];
    for (const j of [0, 2, 4, 6]) {
      if (i !== j) {
        const next = Array(basis.length + 1).fill(0);
        for (const [k, a] of basis.entries()) {
          const scale = a / (nodes[i] - nodes[j]);
          next[k] -= nodes[j] * scale;
          next[k + 1] += scale;
        }
        basis = next;
      }
    }
    for (const [k, a] of basis.entries()) {
      coefficients[k] += a;
    }
  }
  return coefficients;
}

// Only the unsigned speeds on the squared path are supplied. A global
// reversal leaves the product unchanged, so fix one of the four signs.
crossing.predict = function (speeds) {
  if (
    !Array.isArray(speeds) || speeds.length !== 7 ||
    !Array.from(speeds).every((v) => Number.isFinite(v) && v >= 0)
  ) {
    throw new TypeError('Expected seven nonnegative surface speeds');
  }
  const nodes = speeds.map((_, i) => position(i * gap));
  const values = speeds.map((v, i) => v * (1 + nodes[i] ** 2) / slow(elapsed(i * gap)));
  const fits = [];
  for (let signs = 0; signs < 8; signs++) {
    const [a, b, c, d] = cubic(nodes, values, signs);
    const fitsAll = nodes.every((z, i) => {
      const speed = Math.abs(a + z * (b + z * (c + z * d)));
      return Math.abs(speed - values[i]) <= 1e-11;
    });
    if (fitsAll) {
      fits.push((a + b) * (c + d) * slow(elapsed(finish)) ** 2);
    }
  }
  if (!fits.length || Math.max(...fits) - Math.min(...fits) > 1e-10) {
    throw new RangeError('The speeds do not resolve one product at this tolerance');
  }
  return fits[0];
};
