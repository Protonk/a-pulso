// Reproduce the 1.63 s sign test independently of sealed.js. BigInt
// only for the certificate. The horizontal π cancels the vertical π.
// Work in physical coordinates (A,U₁,U₃,…). For j=2i+1, k b_j =
// (-1)^i 2/(5j). See examples/freeboard/sealed.md.
import assert from 'node:assert/strict';

const modes = 64, size = modes + 1;
const unit = 1n << 112n;
const halves = 15, order = 24;
const one = (i, j) => i === j ? unit : 0n;
const matrix = (entry) =>
  Array.from({ length: size }, (_, i) => Array.from({ length: size }, (_, j) => entry(i, j)));
const abs = (x) => x < 0n ? -x : x;
const ceil = (x, y) => (x + y - 1n) / y;
function norm(a) {
  let max = 0n;
  for (const row of a) {
    const sum = row.reduce((s, x) => s + abs(x), 0n);
    if (sum > max) {
      max = sum;
    }
  }
  return max;
}

// Exact common denominator, including 1.63 seconds and the scaling.
// A' = -Σ 224 (-1)^i U_j/(500j)
// U_j' = 3924 (-1)^i A/(500j) - 9j² U_j/100.
let odd = 1n;
for (let j = 1n; j < 2n * BigInt(modes); j += 2n) {
  odd *= j;
}
const divisor = 500n * odd * 100n * (1n << BigInt(halves));
const m = matrix(() => 0n);
for (let i = 1; i < size; i++) {
  const j = BigInt(2 * i - 1);
  const weight = 163n * (i % 2 ? 1n : -1n) * (odd / j);
  m[0][i] = -224n * weight;
  m[i][0] = 3924n * weight;
  m[i][i] = -163n * 45n * j * j * odd;
}
assert.ok(8n * norm(m) <= divisor);

function product(a, b, scale) {
  return matrix((i, j) => {
    let s = 0n;
    for (let k = 0; k < size; k++) {
      s += a[i][k] * b[k][j];
    }
    return s / scale;
  });
}

// Matrix infinity norm in units of 2^-112. A rounded product loses at
// most size units. Horner attenuates earlier errors by at least 1/8.
// The series tail is bounded by twice the first omitted norm majorant.
let p = matrix(one);
for (let i = order; i > 0; i--) {
  p = product(m, p, divisor * BigInt(i));
  for (let j = 0; j < size; j++) {
    p[j][j] += unit;
  }
}
let denominator = 1n;
for (let j = 1; j <= order + 1; j++) {
  denominator *= 8n * BigInt(j);
}
let error = 2n * BigInt(size) + ceil(2n * unit, denominator);
for (let i = 0; i < halves; i++) {
  // (P+D)² - P² = PD + DP + D².
  error = BigInt(size) + ceil((2n * norm(p) + error) * error, unit);
  p = product(p, p, unit);
}

// The initial vector is 8/100 times the first coordinate vector.
// Test both ends in whole micrometres/second, rounding outwards.
function enclose(first, last, lower, upper) {
  let sum = 0n;
  for (let i = first; i <= last; i++) {
    sum += p[i][0];
  }
  const spread = BigInt(last - first + 1) * error;
  assert.ok((sum - spread) * 80000n > lower * unit);
  assert.ok((sum + spread) * 80000n < upper * unit);
  return [Number(lower), Number(upper)];
}
const first = enclose(1, 1, -12513n, -12512n);
const surface = enclose(1, modes, 11157n, 11158n);

// Compare with any longer list, launched with all velocities zero.
// Bound the Euclidean error of the first 64 speeds by 533 μm/s
// and the sum of the omitted absolute speeds by 107 μm/s.
const cutoff = 2n * BigInt(modes);
assert.equal(modes, 64);
assert.ok(
  8n * 981n ** 2n * 8n ** 2n * 163n * 10n ** 12n <
    533n ** 2n * 100n ** 4n * 25n * 9n * 6n * cutoff ** 3n,
);
assert.ok(981n * 8n * 10n ** 6n < 107n * 5n * 100n * 9n * cutoff ** 2n);
assert.ok(surface[0] - 8 * 533 - 107 > 0);
assert.ok(first[1] + 533 + 5000 < 0); // U₁ + half the proposed 0.01 m/s kick
console.log('64 modes at 1.63 s, μm/s', { first, surface });
console.log('Every longer list, μm/s', {
  firstBelow: first[1] + 533,
  surfaceAbove: surface[0] - 8 * 533 - 107,
});
