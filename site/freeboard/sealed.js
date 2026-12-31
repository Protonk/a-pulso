// One horizontal standing wave in a sealed strip. Time is an argument.
// Normalize x = sqrt(g) A and y = sqrt(H/2) U. The energy becomes
// (x² + |y|²)/2. Then x' = -c·y, y' = cx - dy. See Water.Strip.
import { REST as H, RIM, W } from './dimensions.js';
import { G, mixing } from './fluid.js';
import { depthWeight, stripCoupling, stripDecay } from './reading.js';
import { modeKick, sinePath } from './strip-contact.js';

const { cos, exp, expm1, hypot, PI, sin, sqrt } = Math;
const k = PI / W, r = mixing / (H * H), elevationScale = sqrt(G), velocityScale = sqrt(H / 2);

// Eigenvectors satisfy y_j = x c_j / (λ + d_j). Solve
// F(λ) = λ + sum c_j²/(λ+d_j) = 0 once per depth resolution.
// Use a complex Newton iteration for the upper member of the wave pair.
function wave(c, d) {
  let a = 0, b = k * sqrt(G * H);
  for (let step = 0; step < 16; step++) {
    let re = a, im = b, dr = 1, di = 0;
    for (let i = 0; i < c.length; i++) {
      const t = a + d[i], u = c[i] / (t * t + b * b);
      const x = u * t, y = -u * b;
      re += c[i] * x;
      im += c[i] * y;
      dr -= x * x - y * y;
      di -= 2 * x * y;
    }
    const scale = dr * dr + di * di;
    a -= (re * dr + im * di) / scale;
    b -= (im * dr - re * di) / scale;
  }
  return { a, b, pole: 0, shift: a };
}

// One real zero lies between each consecutive pair of poles. Work with
// λ+d_j directly. Recovering it from λ loses digits in the fastest modes.
function decay(c, d, j) {
  const pole = d[j];
  let lo = 0, hi = pole - d[j - 1];
  for (let step = 0; step < 88; step++) {
    const mid = 0.5 * (hi + lo);
    if (lo === mid || hi === mid) {
      break;
    }
    let f = mid - pole;
    for (let i = 0; i < c.length; i++) {
      f += c[i] ** 2 / ((d[i] - pole) + mid);
    }
    if (f > 0) {
      lo = mid;
    } else {
      hi = mid;
    }
  }
  const shift = 0.5 * (hi + lo);
  return { a: shift - pole, b: 0, pole, shift };
}

// The left eigenvector is (x,-y), with no complex conjugation.
// Also measure the defect λv - Lv of this particular computed vector.
function vector(c, d, root) {
  const { a, b, pole, shift } = root;
  const re = new Float64Array(c.length + 1), im = new Float64Array(re.length);
  re[0] = 1;
  let dr = 1, di = 0, hr = a, hi = b, square = 0;
  for (let i = 0; i < c.length; i++) {
    const u = (d[i] - pole) + shift, scale = c[i] / (u * u + b * b);
    const x = scale * u, y = -scale * b;
    re[i + 1] = x;
    im[i + 1] = y;
    dr -= x * x - y * y;
    di -= 2 * x * y;
    hr += c[i] * x;
    hi += c[i] * y;
    square += ((a + d[i]) * x - b * y - c[i]) ** 2 + ((a + d[i]) * y + b * x) ** 2;
  }
  return { a, b, re, im, dr, di, defect: hypot(hr, hi, sqrt(square)) };
}

// Each coefficient contains the contribution of its conjugate if present.
function project(v, initial) {
  const { a, b, re, im, dr, di, defect } = v;
  let x = initial[0], y = 0;
  for (let i = 1; i < initial.length; i++) {
    x -= re[i] * initial[i];
    y -= im[i] * initial[i];
  }
  const z = (b ? 2 : 1) / (dr * dr + di * di);
  const u = (x * dr + y * di) * z, w = (y * dr - x * di) * z;
  const real = new Float64Array(re.length), imag = new Float64Array(re.length);
  let surface = 0, quadrature = 0;
  for (let i = 0; i < re.length; i++) {
    real[i] = u * re[i] - w * im[i];
    imag[i] = w * re[i] + u * im[i];
    if (i) {
      surface += real[i];
      quadrature += imag[i];
    }
  }
  return { a, b, real, imag, surface, quadrature, residual: hypot(u, w) * defect };
}

// Evaluate and integrate the same exponentials from launch. Use expm1
// and the half-angle identity for short intervals.
function evaluate(terms, t, state) {
  let travel = 0;
  for (const { a, b, real, imag, surface, quadrature } of terms) {
    const e = exp(a * t);
    const x = e * cos(b * t), y = e * sin(b * t);
    for (let i = 0; i < state.length; i++) {
      state[i] += x * real[i] - y * imag[i];
    }
    const diff = expm1(a * t) - 2 * e * sin(b * t / 2) ** 2;
    travel += ((a * diff + b * y) * surface - (a * y - b * diff) * quadrature) / (a * a + b * b);
  }
  return travel / velocityScale;
}

// Close to launch, separately rounded exponentials can drown a
// displacement of order t². Evaluate the Taylor polynomial from the
// prescribed initial state while t ||L||∞ ≤ 1/8. No restart here.
function nearLaunch({ c, d }, initial, time, state) {
  state.set(initial);
  const term = initial.slice();
  let travel = 0;
  for (let order = 0; order <= 14; order++) {
    const h = time / (order + 1);
    let drop = 0, speed = 0;
    for (let i = 0; i < d.length; i++) {
      const y = term[i + 1];
      speed += y;
      drop -= c[i] * y;
      term[i + 1] = h * (c[i] * term[0] - d[i] * y);
      state[i + 1] += term[i + 1];
    }
    term[0] = h * drop;
    state[0] += term[0];
    travel += h * speed;
  }
  return travel / velocityScale;
}

function depthBasis(count) {
  const c = new Float64Array(count), d = new Float64Array(count);
  const mean = new Float64Array(count), upper = new Float64Array(count);
  for (let i = 0; i < count; i++) {
    const j = 2 * i + 1;
    mean[i] = depthWeight(j * PI / 2, 1);
    upper[i] = depthWeight(j * PI / 2, 0.5);
    c[i] = stripCoupling(G, H, k, mean[i]);
    d[i] = stripDecay(r, j);
  }
  const roots = [wave(c, d)];
  for (let i = 1; i < count; i++) {
    roots.push(decay(c, d, i));
  }
  if (!(roots[0].b > 0 && roots.every(({ a }) => a < 0))) {
    throw new Error('Unresolved strip spectrum');
  }
  const maxRow = Math.max(c.reduce((s, v) => s + Math.abs(v), 0), ...d.map((v, i) => v + Math.abs(c[i])));
  return { c, d, maxRow, mean, upper, modes: roots.map((root) => vector(c, d, root)) };
}

// Bound the difference from ANY larger odd list with zero extra launch
// coefficients. C/j bounds |c_j|. Each missing speed is at most
// C R/(r j³) in normalized coordinates by variation of constants.
// These are real-arithmetic bounds. The residuals computed by the
// browser are diagnostics, not floating-point interval enclosures.
function extension(n, radius, time) {
  const C = stripCoupling(G, H, k, 2 / PI);
  const low = radius * time * C ** 2 / (6 * r * (2 * n) ** 3);
  const high = radius * C / (4 * r * (2 * n) ** 2);
  const surface = (sqrt(n) * low + high) / velocityScale;
  return { height: low / elevationScale, surface, travel: time * surface };
}

let last;
export function sealedStrip({ height = 0.08, velocity = [], modes = 64 } = {}) {
  if (!Number.isInteger(modes) || modes < 1 || modes > 256) {
    throw new RangeError('Choose 1 to 256 odd depth modes');
  }
  if (
    !Number.isFinite(height) || !(Array.isArray(velocity) || velocity instanceof Float64Array) ||
    velocity.length > modes
  ) {
    throw new RangeError('Supply a finite elevation and at most one speed for each mode');
  }
  const initial = new Float64Array(modes + 1);
  initial[0] = height * elevationScale;
  for (let i = 0; i < velocity.length; i++) {
    if (!Number.isFinite(velocity[i])) {
      throw new RangeError('Each velocity must be finite');
    }
    initial[i + 1] = velocityScale * velocity[i];
  }
  const radius = hypot(...initial);
  if (!(radius < H * elevationScale)) {
    throw new RangeError('Launch energy does not ensure a wet strip');
  }
  if (last?.modes.length !== modes) {
    last = depthBasis(modes);
  }
  const basis = last;
  const terms = basis.modes.map((v) => project(v, initial));
  const check = new Float64Array(initial.length);
  evaluate(terms, 0, check);
  const mismatch = hypot(...check.map((v, i) => v - initial[i]));
  const defect = terms.reduce((sum, term) => sum + term.residual, 0);
  if (!(mismatch <= 1e-10 * radius && defect <= 1e-8 * radius)) {
    throw new Error('Unresolved launch or strip equation');
  }
  function at(time) {
    if (!Number.isFinite(time) || time < 0 || time > Number.MAX_SAFE_INTEGER) {
      throw new RangeError('Expected elapsed seconds between 0 and Number.MAX_SAFE_INTEGER');
    }
    const state = new Float64Array(initial.length);
    const travel = time * basis.maxRow <= 0.125
      ? nearLaunch(basis, initial, time, state)
      : evaluate(terms, time, state);
    const speeds = state.slice(1);
    let upper = 0, mean = 0, surface = 0;
    for (let i = 0; i < modes; i++) {
      speeds[i] /= velocityScale;
      upper += speeds[i] * basis.upper[i];
      mean += speeds[i] * basis.mean[i];
      surface += speeds[i];
    }
    const elevation = state[0] / elevationScale;
    return {
      time,
      height: elevation,
      velocity: speeds,
      upper,
      lower: 2 * mean - upper,
      mean,
      surface,
      travel,
      energy: hypot(...state) ** 2 / 2,
      tail: extension(modes, radius, time),
      atDepth(fraction) {
        if (!(Number.isFinite(fraction) && fraction >= 0 && fraction <= 1)) {
          throw new RangeError('Depth fraction must lie in [0,1]');
        }
        if (fraction === 1) {
          return 0;
        }
        let u = 0;
        for (let i = 0; i < modes; i++) {
          u += (state[i + 1] / velocityScale) * cos((2 * i + 1) * PI * fraction / 2);
        }
        return u;
      },
    };
  }
  // A numerical question for the weir. Exclude intervals in time order
  // using |A'| ≤ 2 sqrt(H E₀) ||k b||₂ in the retained strip. Charge
  // the height error for longer lists at the right endpoint. Floating
  // comparisons are diagnostics. See rim.py for the rational examples.
  function firstRim(until, rim = RIM) {
    if (!Number.isFinite(rim) || rim <= 0) {
      throw new RangeError('Use a positive freeboard');
    }
    const end = at(until);
    if (Math.abs(height) >= rim) {
      return { status: 'reached', earliest: 0, by: 0 };
    }
    if (radius < rim * elevationScale) {
      return { status: 'clear' };
    }
    const speed = k * sqrt(2 * H) * radius * hypot(...basis.mean);
    let earliest;
    function visit(left, right, lastValue, depth) {
      const mid = (left + right) / 2;
      const p = at(mid);
      if (Math.abs(p.height) + speed * (right - left) / 2 + lastValue.tail.height < rim) {
        return null;
      }
      if (depth > 0) {
        return visit(left, mid, p, depth - 1) ?? visit(mid, right, lastValue, depth - 1);
      }
      earliest ??= left;
      for (const sample of [p, lastValue]) {
        if (Math.abs(sample.height) - sample.tail.height >= rim) {
          return { status: 'reached', earliest, by: sample.time };
        }
      }
      return null;
    }
    return visit(0, until, end, 12) ??
      (earliest === undefined ? { status: 'clear' } : { status: 'unresolved', earliest });
  }
  return { modes, at, firstRim, mismatch, defect };
}

// Only a physical intervention starts another exponential. An observation
// at an earlier time does not change the run. A kick there replaces the
// later branch. Events at the same date keep their insertion order.
export function stripRun(options = {}) {
  let solution = sealedStrip(options);
  const { modes } = solution;
  const initial = solution.at(0);
  const starts = [{
    time: 0,
    height: initial.height,
    velocity: initial.velocity,
    travel: 0,
    radius: sqrt(2 * initial.energy),
    supplied: 0,
    removed: 0,
  }];
  let cached = starts[0];

  function segment(time) {
    if (!Number.isFinite(time) || time < 0 || time > Number.MAX_SAFE_INTEGER) {
      throw new RangeError('Expected a nonnegative observation date in seconds');
    }
    let i = starts.length - 1;
    while (time < starts[i].time) {
      i--;
    }
    if (starts[i] !== cached) {
      const start = starts[i];
      solution = sealedStrip({ height: start.height, velocity: start.velocity, modes });
      cached = start;
    }
    return i;
  }

  function at(time) {
    const i = segment(time), start = starts[i];
    const state = solution.at(time - start.time);
    const travel = start.travel + state.travel;
    // Superposition bounds the tail of the full dated experiment.
    // Each prescribed kick contributes for at most the elapsed time.
    return {
      ...state,
      time,
      travel,
      tail: extension(modes, start.radius, time),
      tip: (x) => sinePath(x, travel),
      last: start.event,
      count: i,
      supplied: start.supplied,
      removed: start.removed,
    };
  }

  function kick(time, change) {
    const before = at(time);
    const result = modeKick(before.velocity[0], change);
    const velocity = before.velocity.slice();
    velocity[0] = result.velocity;
    const height = before.height;
    const next = sealedStrip({ height, velocity, modes });
    const event = Object.freeze({ time, change, work: result.work });
    const radius = starts[before.count].radius + velocityScale * Math.abs(change);
    // Keep the cost even when the next push undoes this one at the
    // same date. See Water.StripContact.paired_work.
    const supplied = before.supplied + Math.max(result.work, 0);
    const removed = before.removed + Math.max(-result.work, 0);
    const start = { time, height, velocity, travel: before.travel, event, radius, supplied, removed };
    starts.length = before.count + 1;
    starts.push(start);
    solution = next;
    cached = start;
    return event;
  }
  return { modes, at, kick, events: () => starts.slice(1).map((s) => s.event) };
}
