// node examples/freeboard/sealed.mjs
// Direct observations independent of the strip's choice of eigenvectors.
import assert from 'node:assert/strict';
import { sealedStrip } from '../../site/freeboard/sealed.js';

const H = 1.12, g = 9.81, width = 5, r = 0.09;
const near = (x, y, eps = 2e-12) => assert.ok(Math.abs(x - y) <= eps, `${x} vs ${y}`);
const run = sealedStrip(), trial = run.at(1.63);
assert.equal(run.modes, 64);
// The intervals come from certify-strip.mjs, in micrometres per second.
const first = trial.velocity[0] * 1e6, surface = trial.surface * 1e6;
assert.ok(-12513 < first && first < -12512);
assert.ok(11157 < surface && surface < 11158);
assert.ok(trial.mean < 0 && trial.lower < 0 && trial.upper > 0);
assert.ok(trial.surface > trial.tail.surface);
assert.ok(trial.velocity[0] + Math.sqrt(2 * g / H) * trial.tail.height < -0.005);
console.log('At 1.63 s, first mode and surface (μm/s)', first, surface);

// One-mode height solves A'' + r A' + 8gH A/width² = 0. From rest,
// the travel can also be read from the change in height.
const single = sealedStrip({ modes: 1 });
const omega = Math.sqrt(8 * g * H / width ** 2 - r ** 2 / 4);
for (const time of [0, 0.001, 0.53, 1.63, 8, 100]) {
  const p = single.at(time);
  const a = 0.08 * Math.exp(-r * time / 2), b = Math.sin(omega * time) / omega;
  near(p.height, a * (Math.cos(omega * time) + r * b / 2));
  near(p.surface, 4 * g * a * b / width);
  near(p.travel, (0.08 - p.height) * width / (2 * H));
}
assert.ok(single.at(1.63).velocity[0] > 0);

// Compare the derivative of each returned row with its equation in
// physical units. k bⱼ = 2 (−1)ⁱ/(width j) for j = 2i + 1.
function equations(strip, time, dt) {
  const p = strip.at(time);
  const before = strip.at(time - dt), after = strip.at(time + dt);
  const left = strip.at(time - 2 * dt), right = strip.at(time + 2 * dt);
  const slope = (f) => (8 * (f(after) - f(before)) - (f(right) - f(left))) / (12 * dt);
  let rise = 0, dissipation = 0, energy = g * p.height ** 2 / 2;
  let mean = 0, upper = 0, surface = 0;
  for (const [i, u] of p.velocity.entries()) {
    const j = 2 * i + 1, weight = 2 * (-1) ** i / (width * j);
    const acceleration = 2 * g * weight * p.height - r * j ** 2 * u;
    near(slope((q) => q.velocity[i]), acceleration, 2e-8 * (1 + Math.abs(acceleration)));
    rise -= H * weight * u;
    dissipation += H * r * j ** 2 * u ** 2 / 2;
    energy += H * u ** 2 / 4;
    mean += 2 * (-1) ** i * u / (Math.PI * j);
    upper += 2 * Math.SQRT2 * (i % 4 < 2 ? u : -u) / (Math.PI * j);
    surface += u;
  }
  near(slope((q) => q.height), rise, 2e-8);
  near(slope((q) => q.energy), -dissipation, 2e-8 * (1 + dissipation));
  near(slope((q) => q.travel), surface, 2e-8);
  near(p.energy, energy);
  near(p.mean, mean);
  near(p.upper, upper);
  near(p.lower, 2 * mean - upper);
  near(p.surface, surface);
  near(p.atDepth(0), surface);
  near(p.atDepth(1), 0);
}
equations(run, 1.63, 1e-5);
const fast = new Float64Array(256);
fast[255] = 0.3;
const last = sealedStrip({ height: 0, modes: 256, velocity: fast });
equations(last, 3e-5, 1e-7);

// Integrate the velocity equations between two readings. Each integrated
// speed is an affine function of the height integral. The change in height
// determines that last unknown, hence the sum of all integrated speeds.
function travelBetween(a, b) {
  let drop = (a.height - b.height) / H, divisor = 0, constant = 0, factor = 0;
  for (const [i, u] of a.velocity.entries()) {
    const j = 2 * i + 1, weight = 2 * (-1) ** i / (width * j);
    const base = (u - b.velocity[i]) / (r * j ** 2);
    const gain = 2 * g * weight / (r * j ** 2);
    drop -= weight * base;
    divisor += weight * gain;
    constant += base;
    factor += gain;
  }
  return constant + factor * drop / divisor;
}

// At a shifted date a new launch needs the whole retained profile.
// Its signed integral starts from zero and adds to the previous integral.
function compose(strip, start, elapsed) {
  const { modes } = strip;
  const at = strip.at(start), direct = strip.at(start + elapsed);
  const restarted = sealedStrip({ modes, height: at.height, velocity: at.velocity });
  const end = restarted.at(elapsed);
  near(restarted.at(0).travel, 0);
  near(at.travel + end.travel, direct.travel);
  near(end.travel, travelBetween(at, direct));
  for (const key of ['height', 'energy', 'surface', 'mean', 'lower', 'upper']) {
    near(end[key], direct[key]);
  }
  for (let i = 0; i < modes; i++) {
    near(end.velocity[i], direct.velocity[i]);
  }
  near(end.atDepth(0.37), direct.atDepth(0.37));
}
compose(last, 1e-5, 2e-5);
compose(run, 0.77, 0.86);
const launch = { height: -0.07, velocity: [0.3, -0.09, 0.13] };
const mixed = sealedStrip(launch);
equations(mixed, 0.05, 1e-5);
compose(mixed, 1.63, 0);
compose(mixed, 1.63, 2.05);
near(mixed.at(1e-12).travel / 1e-12, 0.34, 1e-10);
near(mixed.at(0).atDepth(0.5), (0.3 + 0.09 - 0.13) / Math.SQRT2);

// The two launches of §2.3 still have the same layer readings and energy
// in the strip. Retaining only those values cannot specify a restart.
const pair = [[0.5, -1], [0.5, -8 / 17, 15 / 17]].map((velocity) => sealedStrip({ height: 0, velocity }));
const [a, b] = pair.map((strip) => strip.at(0));
for (const key of ['height', 'lower', 'upper', 'energy']) {
  near(a[key], b[key]);
}
assert.ok(a.surface < 0 && b.surface > 0);
assert.ok(Math.abs(pair[0].at(0.5).height - pair[1].at(0.5).height) > 0.001);

// Compare only launches with zero added velocities. Check the joint
// normalized error of the retained rows as well as both surface readings.
for (const initial of [{}, launch]) {
  const larger = sealedStrip({ ...initial, modes: 256 });
  for (const modes of [3, 8, 32, 64, 128]) {
    const smaller = sealedStrip({ ...initial, modes });
    for (const t of [0, 1e-5, 0.1, 1.63, 5]) {
      const p = smaller.at(t), q = larger.at(t);
      const delta = p.velocity.map((u, i) => u - q.velocity[i]);
      const error = Math.hypot(p.height - q.height, Math.sqrt(H / (2 * g)) * Math.hypot(...delta));
      assert.ok(error <= p.tail.height + 2e-12);
      near(p.surface, q.surface, p.tail.surface + 2e-12);
      near(p.travel, q.travel, p.tail.travel + 2e-12);
    }
  }
}
const hidden = sealedStrip({ modes: 65, velocity: [...new Float64Array(64), 0.03] });
assert.ok(hidden.at(0).surface > run.at(0).tail.surface);

// A zero launch stays at rest. Very late readings settle but the integral
// remembers earlier motion. A minute of display queries uses one launch.
const rest = sealedStrip({ height: 0 });
for (const time of [0, 1.63, Number.MAX_SAFE_INTEGER]) {
  const p = rest.at(time);
  near(p.energy, 0);
  near(p.travel, 0);
}
const late = run.at(Number.MAX_SAFE_INTEGER);
near(late.energy, 0);
near(late.travel, run.at(10000).travel);
near(late.travel, travelBetween(run.at(0), late));
const start = performance.now();
let previous = run.at(0).energy;
for (let i = 1; i <= 7200; i++) {
  const p = run.at(i / 120);
  assert.ok(p.energy >= 0 && p.energy <= previous + 2e-13);
  assert.ok(Math.abs(p.height) < H && Number.isFinite(p.travel));
  previous = p.energy;
}
console.log('7200 direct 64-mode readings including checks (ms)', Math.round(performance.now() - start));
near(run.at(1.63).surface, trial.surface);
// The launch has no velocity. Its first displacement is quadratic.
let acceleration = 0;
for (let i = 0; i < run.modes; i++) {
  acceleration += 4 * g * 0.08 * (-1) ** i / (width * (2 * i + 1));
}
near(run.at(1e-16).travel / 1e-32, acceleration / 2);
const detached = run.at(0.7);
detached.velocity[0] = -1;
near(detached.atDepth(0), detached.surface);

for (
  const invalid of [
    { modes: 0 },
    { modes: 257 },
    { modes: 2.5 },
    { height: NaN },
    { height: H },
    { velocity: [5] },
    { velocity: [Infinity] },
    { velocity: [0, 0], modes: 1 },
    { velocity: null },
  ]
) {
  assert.throws(() => sealedStrip(invalid), RangeError);
}
for (const time of [-1, NaN, Infinity, Number.MAX_SAFE_INTEGER + 1]) {
  assert.throws(() => run.at(time), RangeError);
}
for (const fraction of [-0.01, NaN, Infinity, 1.01]) {
  assert.throws(() => trial.atDepth(fraction), RangeError);
}

// The weir must ask about earlier dates even for a dry endpoint.
for (const modes of [8, 64]) {
  const meet = (s) => sealedStrip({ height: 0, modes, velocity: [1.56, 0.6 * s, s, -0.7 * s, -0.9 * s] });
  assert.equal(meet(1).firstRim(1).status, 'clear');
  const reached = meet(-1).firstRim(1);
  assert.equal(reached.status, 'reached');
  assert.ok(0.66 < reached.earliest && reached.earliest <= reached.by && reached.by < 0.68);
  assert.ok(Math.abs(meet(-1).at(1).height) < 0.322);
}
assert.equal(sealedStrip({ height: 0, modes: 2, velocity: [1.56, 0.6] }).firstRim(1).status, 'unresolved');
assert.deepEqual(run.firstRim(0, 0.08), { status: 'reached', earliest: 0, by: 0 });
assert.deepEqual(run.firstRim(4), { status: 'clear' });
assert.throws(() => run.firstRim(-1), RangeError);
assert.throws(() => run.firstRim(1, 0), RangeError);
