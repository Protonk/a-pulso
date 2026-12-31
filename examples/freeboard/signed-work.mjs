// node examples/freeboard/signed-work.mjs
// Signed inputs drive the response to discharge with the sealed launch
// subtracted. See signed-work.md for the proof in exact arithmetic.
import assert from 'node:assert/strict';
import { REST as H, W } from '../../site/freeboard/dimensions.js';
import { mixing } from '../../site/freeboard/fluid.js';
import { openStrip } from '../../site/freeboard/toys.js';

const { abs, min, PI, sqrt } = Math;
const r = mixing / (H * H);

// Subtract both terms of the lower bound on sum q_i drop_i. In the
// symmetric matrix a weight at positive lag is split across two entries.
// Cholesky tests every direction at this length, up to roundoff.
function test(modes, step) {
  const { steps, direct: a, weights } = openStrip({ modes, velocity: [], steps: 224, step });
  const w = weights();
  const margin = a / PI ** 2 * min(1, W * a * r / PI);
  const rows = [];
  let least = Infinity;
  for (let i = 0; i < steps; i++) {
    const row = new Float64Array(i + 1);
    rows.push(row);
    for (let j = 0; j <= i; j++) {
      let x = (j === i ? w[0] - margin : w[i - j] / 2) - step / (2 * W);
      for (let k = 0; k < j; k++) {
        x -= row[k] * rows[j][k];
      }
      if (i === j) {
        assert.ok(x > 0);
        least = min(least, x);
        row[j] = sqrt(x);
      } else {
        row[j] = x / rows[j][j];
      }
    }
  }
  return least;
}

for (const modes of [1, 8, 64, 256]) {
  const { roundTrip } = openStrip({ modes, velocity: [], steps: 1 });
  const steps = [1e-8, roundTrip / 40, roundTrip / (40 + sqrt(2)), 0.1];
  console.log('Depth modes, least Cholesky pivot', modes, min(...steps.map((dt) => test(modes, dt))));
}

// Outside the browser range, take Δ=a=1, W=2, r=400 and one mode.
// Up to time 4 no return does work. Square the series for 1 + ψ
// to recover the four coefficients needed for the local memory.
const root = sqrt(401), b = [root - 1];
for (let k = 1; k <= 3; k++) {
  let value = 400;
  for (let j = 1; j < k; j++) {
    value -= b[j] * b[k - j];
  }
  b.push(value / (2 * root));
}

// Compare two continuous drives by integrating q times the drop on
// each linear segment. Two Gauss nodes integrate these cubics exactly.
function work(q) {
  const ticks = (q.length - 1) / 4;
  const volume = [0];
  for (let i = 1; i < q.length; i++) {
    volume.push(volume[i - 1] + (q[i - 1] + q[i]) / (2 * ticks));
  }
  function primitive(i, f) {
    return i < 0 ? 0 : volume[i] + f / ticks * (q[i] + f * (q[i + 1] - q[i]) / 2);
  }
  let total = 0;
  for (let i = 0; i < q.length - 1; i++) {
    for (const f of [0.5 - 0.5 / sqrt(3), 0.5 + 0.5 / sqrt(3)]) {
      const flux = q[i] + f * (q[i + 1] - q[i]);
      let drop = flux;
      for (let k = 0; k < b.length; k++) {
        const j = i - k * ticks;
        drop += b[k] * (primitive(j, f) - primitive(j - ticks, f));
      }
      total += flux * drop / (2 * ticks);
    }
  }
  return total;
}

const fine = [0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0];
const coarse = fine.filter((_, i) => i % 3 === 0);
assert.deepEqual(coarse, [0, -1, 0, 1, 0]);
const resolved = work(fine), reconstructed = work(coarse);
const nodal = 2 + b[0] - (b[1] + b[2]) / 2;
assert.ok(abs(resolved - (109 - 359953013 / (160801 * root)) / 72) < 1e-13);
assert.ok(resolved < -0.038 && reconstructed > 10.5 && nodal > 12.2);
console.log('Same whole-step readings, three work measurements', { resolved, reconstructed, nodal });
