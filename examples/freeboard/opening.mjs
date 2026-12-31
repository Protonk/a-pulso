// node examples/freeboard/opening.mjs
// Opus 5.6 proposed reading the drop per unit release just after contact.
// One damped depth, with either all horizontal waves or a finite cosine list.
import assert from 'node:assert/strict';
import { openStrip } from '../../site/freeboard/wall.js';

const { abs, cos, exp, expm1, max, PI, sin, sqrt } = Math;
const g = 9.81, depth = 1.12, width = 5, rim = 0.12, velocity = 0.9;
const c = sqrt(8 * g * depth) / PI, r = 0.09, a = r / 2;
const frequency = (m) => sqrt((m * PI * c / width) ** 2 - a * a);
const omega = frequency(1), slope = 2 * depth * velocity / width;
const factor = sqrt(g) * (2 / 3) ** 1.5;
const outflow = (head) => factor * max(0, head) ** 1.5;

// A right-wall contact at launch. Evaluate F−h from the analytic damped
// standing wave without subtracting two almost equal elevations.
function excess(t) {
  const x = omega * t, decay = exp(-a * t);
  return rim * (expm1(-a * t) - 2 * decay * sin(x / 2) ** 2) +
    (slope + a * rim) / omega * decay * sin(x);
}

// Only the direct path contributes before a round trip. Expand its
// transform sqrt(1+r/s)/c in 1/s and invert the regular part termwise.
const full = {
  atom: 1 / c,
  density(t) {
    let term = r / (2 * c), sum = term;
    for (let j = 2; j <= 10; j++) {
      term *= (1.5 - j) * r * t / (j * (j - 1));
      sum += term;
    }
    return sum;
  },
};

// Invert each (s+r)/(s²+rs+(mπc/W)²) and include the spatial mean.
function listed(count) {
  const frequencies = Array.from({ length: count }, (_, i) => frequency(i + 1));
  return {
    atom: 0,
    density(t) {
      let sum = 0;
      for (const w of frequencies) {
        sum += cos(w * t) + a / w * sin(w * t);
      }
      return (1 + 2 * exp(-a * t) * sum) / width;
    },
  };
}

function diagnostic(head, q) {
  assert.ok(q > 0);
  return (head - (q / factor) ** (2 / 3)) / q;
}

// Solve the nonlinear law using the whole preceding history. Trapezoids
// give the present value half weight in the regular convolution. q(0)=0.
function solve(kernel, t, steps = 512) {
  assert.ok(0 < t && t < 2 * width / c && r * t < 0.02);
  const step = t / steps;
  const weights = Float64Array.from({ length: steps }, (_, j) => step * kernel.density(j * step));
  const current = kernel.atom + weights[0] / 2;
  const q = new Float64Array(steps + 1);
  for (let i = 1; i <= steps; i++) {
    let past = 0;
    for (let j = 1; j < i; j++) {
      past += weights[j] * q[i - j];
    }
    const head = excess(i * step) - past;
    let lo = 0, hi = outflow(head);
    for (let j = 0; j < 54; j++) {
      const mid = (lo + hi) / 2;
      if (mid < outflow(head - current * mid)) {
        lo = mid;
      } else {
        hi = mid;
      }
    }
    q[i] = (lo + hi) / 2;
  }
  return { q: q[steps], A: diagnostic(excess(t), q[steps]) };
}

const launch = { height: -rim, velocity: [velocity], modes: 1, rim };
function computed(t, steps) {
  const run = openStrip({ ...launch, steps, step: t / steps });
  const row = run.at(steps);
  const A = diagnostic(row.sealed - rim, row.q);
  relative(row.dropPerFlux, A, 1e-8);
  return A;
}

function relative(value, target, tolerance) {
  assert.ok(abs(value / target - 1) < tolerance, `${value} versus ${target}`);
}

// Fixed finite lists first. On a curved sealed launch the t³ loss is
// relative to the outflow at F−h. Linearizing F instead introduces an
// earlier t^(5/2) term that is visible even without any wall response.
const early = 1e-5, free = outflow(excess(early)), response = solve(full, early);
relative(response.A, 1 / c, 1e-6);
relative((free - response.q) / early ** 2, 1.5 * (factor * slope) ** 2 / c, 0.003);
const curvature = -r * slope - (PI * c / width) ** 2 * rim;
const curved = (solve(listed(1), early).q - outflow(slope * early)) / early ** 2.5;
relative(curved, 0.75 * factor * sqrt(slope) * curvature, 0.003);
const rows = [{ waves: 'all', A: response.A }];
for (const count of [1, 8, 64, 512]) {
  const cut = solve(listed(count), early), peak = (2 * count + 1) / width;
  assert.ok(response.q < cut.q && cut.q < free);
  relative(cut.A / early, 0.4 * peak, 0.0001);
  relative((free - cut.q) / early ** 3, 0.6 * peak * (factor * slope) ** 2, 0.0001);
  rows.push({ waves: count, A: cut.A });
}
console.log('Head drop per release at 10 μs (s/m), by nonconstant horizontal wave count');
console.table(rows);

// A first grid release tests the direct term but poorly resolves the
// memory of a curved ramp. Compare at the same date with more samples.
const date = 0.001;
const memoryRate = (A) => (A - 1 / c) / date;
const reference = memoryRate(solve(full, date).A);
const first = memoryRate(computed(date, 1)), refined = memoryRate(computed(date, 128));
relative(reference, r / (5 * c), 0.005);
relative(first, r / (4 * c), 0.001);
assert.ok(first > 1.2 * reference);
relative(refined, reference, 0.0001);
console.log('At 1 ms, (A−1/c)/t in 1/m', { reference, first, refined });

// The intercept needs a first opening. Past releases can leave a finite
// head drop when the current release is arbitrarily small at reopening.
const hz = 480, run = openStrip({ ...launch, step: 1 / hz, steps: 4 * hz });
assert.equal(run.at(0).dropPerFlux, null);
assert.ok(run.at(3 * hz).volume > 0);
assert.equal(run.at(3 * hz).dropPerFlux, null);
let reopened = 3 * hz;
while (reopened < run.steps && run.at(reopened).q === 0) {
  reopened++;
}
const row = run.at(reopened);
assert.ok(row.returnDrop > 0.003 && row.dropPerFlux > 500);
relative(row.dropPerFlux, diagnostic(row.sealed - rim, row.q), 1e-8);
console.log('First reopened sample at 480 Hz, time (s) and A (s/m)', row.time, row.dropPerFlux);

// Joint refinement at fixed z=(2M+1)c t/W. The rescaled cosine kernel
// approaches a signed sinc. At contact q(t−u t)/q(t) approaches (1−u)^(3/2).
function profile(z) {
  let sum = 0;
  for (let i = 0; i < 4096; i++) {
    const u = (i + 0.5) / 4096;
    sum += 2 * sin(PI * z * u / 2) / (PI * u) * (1 - u) ** 1.5;
  }
  return sum / 4096;
}

const z = 2.5, limit = profile(z);
let previous = Infinity;
for (const count of [16, 64, 256, 1024, 4096]) {
  const kernel = listed(count), tick = width / ((2 * count + 1) * c);
  const value = c * solve(kernel, z * tick).A;
  const error = abs(value - limit);
  relative(c * solve(kernel, z * tick, 256).A, value, 1e-5);
  assert.ok(error < previous);
  previous = error;
  console.log('M, cA at z=2.5, limiting profile', count, value, limit);
}
assert.ok(previous < 0.002 && limit > 0.745 && limit < 0.746);

// Integrate the actual finite response. A positive rectangular pulse of
// duration half a tick raises the listed head at 3.25 ticks. This is a
// prescribed release, separate from the nonlinear opening above.
const count = 512, kernel = listed(count), tick = width / ((2 * count + 1) * c);
let front = 0, later = 0, fullLater = 0;
for (let i = 0; i < 256; i++) {
  const u = (i + 0.5) / 256;
  front += c * kernel.density(2 * u * tick) * 2 * tick / 256;
  const age = (3.25 - 0.5 * u) * tick;
  later += c * kernel.density(age) * 0.5 * tick / 256;
  fullLater += c * full.density(age) * 0.5 * tick / 256;
}
assert.ok(front > 1.17 && front < 1.19 && later < -0.1 && fullLater > 0);
console.log('Scaled area through two ticks and scaled drops at 3.25 ticks', { front, later, fullLater });
