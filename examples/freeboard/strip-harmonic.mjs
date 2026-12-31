// node examples/freeboard/strip-harmonic.mjs
// A quadratic control on a sealed strip. Only the first harmonic's
// fitted normal stress drives the second. Momentum is divided by the
// resting depth H throughout. This omits feedback from 2k, layer
// remapping, moving depth corrections, spill and material trajectories.
import assert from 'node:assert/strict';
import { REST as H, W } from '../../site/freeboard/dimensions.js';
import { DT, DX, G, mixing, NX, NY, Pool } from '../../site/freeboard/fluid.js';
import { amplitudes, contrastSquare, depthWeight, meanSquare } from '../../site/freeboard/reading.js';
import { sealedStrip } from '../../site/freeboard/sealed.js';
import { Slabs } from '../../site/freeboard/stress.js';

const { abs, PI, sin } = Math;
const k = PI / W, r = mixing / (H * H);
const b1 = depthWeight(PI / 2, 1), b3 = depthWeight(3 * PI / 2, 1);
const near = (x, y, tolerance = 1e-12) => assert.ok(abs(x - y) <= tolerance, `${x} vs ${y}`);
function agree(x, y) {
  assert.equal(x.length, y.length);
  x.forEach((v, i) => near(v, y[i]));
}

// Water.Strip.generator at horizontal frequency k. At 2k double the
// pressure and surface coupling, keeping both vertical decay rates.
const p = -H * k * b1, q = -H * k * b3;
const u = 2 * G * k * b1, v = 2 * G * k * b3;
function products(h, a, b) {
  return [h * h, h * a, h * b, a * a, a * b, b * b];
}

function launch(m, s) {
  const { a, b } = amplitudes(m / H, s / H);
  return [0, a, b, ...products(0, a, b), 0, 0, 0];
}

// From the six products reconstruct Q ± R, the half-column averages
// of squared velocity. The corresponding fluxes are H(Q ± R) sin²(ky).
// Negative differentiation in y gives -kH(Q ± R) sin(2ky). Fit
// both halves of that change in momentum divided by H. This preserves
// the two half averages. An orthogonal projection would change them.
function rate([h, a, b, hh, ha, hb, aa, ab, bb, h2, a2, b2]) {
  const Q = (aa + bb) / 2, R = (aa + 2 * ab - bb / 3) / PI;
  const force = amplitudes(Q, R);
  return [
    p * a + q * b,
    u * h - r * a,
    v * h - 9 * r * b,
    // Differentiate each product using the first three equations.
    2 * (p * ha + q * hb),
    p * aa + q * ab + u * hh - r * ha,
    p * ab + q * bb + v * hh - 9 * r * hb,
    2 * (u * ha - r * aa),
    u * hb + v * ha - 10 * r * ab,
    2 * (v * hb - 9 * r * bb),
    // The last three coefficients carry the response at 2k.
    2 * (p * a2 + q * b2),
    2 * u * h2 - r * a2 - k * force.a,
    2 * v * h2 - 9 * r * b2 - k * force.b,
  ];
}

// Evaluate exp(time L) directly by Horner's rule. Index i counts powers.
// For 0 ≤ time ≤ 1 the omitted operator norm is below 2 × 20^113 / 113!
// in real arithmetic. This bound excludes floating-point errors.
const columns = Array.from(
  { length: 12 },
  (_, i) => rate(Array.from({ length: 12 }, (_, j) => Number(i === j))),
);
for (let row = 0; row < 12; row++) {
  assert.ok(columns.reduce((s, c) => s + abs(c[row]), 0) < 20);
}
function at(initial, time) {
  assert.ok(0 <= time && time <= 1);
  let answer = initial;
  for (let i = 112; i > 0; i--) {
    answer = rate(answer).map((x, j) => initial[j] + time * x / i);
  }
  return answer;
}

function mean2(state) {
  return H * (b1 * state[10] + b3 * state[11]);
}

// A single vertical cosine tests the factor of two in the derivative of the square.
const unit = [0, 1, 0, ...products(0, 1, 0), 0, 0, 0];
near(mean2(rate(unit)), -k * H / 2);
near(rate(rate(unit))[9], H * k * k);
const w1 = depthWeight(PI / 2, 0.5) - b1, w3 = depthWeight(3 * PI / 2, 0.5) - b3;
const contrast2 = (state) => H * (w1 * state[10] + w3 * state[11]);
near(contrast2(rate(unit)), -k * H / PI);

const m = 0.35, s = 0.20;
const plus = launch(m, s), minus = launch(m, -s);
for (const start of [plus, minus]) {
  const [, a, b] = start;
  const { mean, contrast } = Pool.normalStress(H, m, start === plus ? s : -s);
  near(mean, H * meanSquare(a, b));
  near(contrast, H * contrastSquare(a, b));
  near(mean2(rate(start)), -k * mean);
  near(contrast2(rate(start)), -k * contrast);
  const strip = sealedStrip({ height: 0, velocity: [a, b], modes: 2 });
  for (const time of [1, 0.05, 0, 0.5]) {
    const linear = strip.at(time), state = at(start, time);
    agree(state.slice(0, 3), [linear.height, ...linear.velocity]);
    agree(state.slice(3, 9), products(...state.slice(0, 3)));
  }
  const early = at(start, 0.35), late = at(start, 1);
  agree(at(early, 0.65), late);
  // A restart also needs the second harmonic that has already been made.
  assert.ok(abs(mean2(at(early.slice().fill(0, 9), 0.65)) - mean2(late)) > 1e-6);
}

// Water.Stress.swap fixes both the sign and the size at launch.
const C = PI ** 2 * (5 - 4 * Math.SQRT2) / 8;
const slope = mean2(rate(plus)) - mean2(rate(minus));
near(slope, -k * C * m * s / H);
near(rate(rate(plus))[9] - rate(rate(minus))[9], -2 * k * slope);
assert.ok(slope > 0);
function difference(t, scale = 1) {
  const a = at(launch(m * scale, s * scale), t), b = at(launch(m * scale, -s * scale), t);
  return [mean2(a) - mean2(b), a[9] - b[9]];
}
console.log('Signed 2k response under a layer swap. Initial momentum rate (m²/s²)', slope);
// The momentum difference reverses first among these readings.
for (const [t, momentumSign, surfaceSign] of [[0.05, 1, -1], [0.5, -1, -1], [1, -1, 1]]) {
  const pair = difference(t);
  assert.equal(Math.sign(pair[0]), momentumSign);
  assert.equal(Math.sign(pair[1]), surfaceSign);
  agree(difference(t, -1), pair);
  agree(difference(t, 0.5), pair.map((x) => x / 4));
  console.log('Seconds, mean momentum (m²/s), elevation (m)', t, ...pair);
}

// Independent check at launch only, before mixing. Tick zero sweeps y
// first. Rusanov speed and pressure agree across the two trials. Reflection
// extends the squared sine evenly. Remapping preserves mean momentum.
// The uniform x sweep leaves every row alone.
function firstSweep(Model, shear, duration) {
  const pool = new Model(Infinity, duration);
  for (let j = 0; j < NY; j++) {
    const w = sin(k * (j + 0.5) * DX);
    pool.my.fill(m * w, j * NX, (j + 1) * NX);
    pool.sy.fill(shear * w, j * NX, (j + 1) * NX);
  }
  let row;
  pool.step({
    afterTransport(grid, elapsed) {
      assert.equal(elapsed, duration);
      row = Array.from({ length: NY }, (_, j) => grid.my[j * NX]);
    },
  });
  return row;
}

function measured(Model, duration) {
  const a = firstSweep(Model, s, duration), b = firstSweep(Model, -s, duration);
  const wave = a.map((_, j) => sin(2 * k * (j + 0.5) * DX));
  const samples = a.map((x, j) => (x - b[j]) / duration);
  const coefficient = 2 * samples.reduce((z, x, j) => z + x * wave[j], 0) / NY;
  agree(samples, wave.map((x) => coefficient * x));
  return coefficient;
}

// The centred difference on the squared sine contributes this factor.
const sinc = sin(2 * k * DX) / (2 * k * DX);
for (const dt of [DT, DT / 100]) {
  const fitted = measured(Pool, dt), slabs = measured(Slabs, dt);
  near(fitted, slope * sinc);
  near(slabs, 0);
  console.log('First sweep duration (s), fitted and uniform layer rates (m²/s²)', dt, fitted, slabs);
}
