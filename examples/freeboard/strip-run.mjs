// node examples/freeboard/strip-run.mjs
// Dated modal impulses. Querying a time leaves every event in place.
import assert from 'node:assert/strict';
import { sealedStrip, stripRun } from '../../site/freeboard/sealed.js';
import { sinePath } from '../../site/freeboard/strip-contact.js';
import { CREST, REST, W } from '../../site/freeboard/dimensions.js';

const near = (x, y, eps = 2e-12) => assert.ok(Math.abs(x - y) <= eps, `${x} vs ${y}`);
const target = 1.63;
function same(a, b) {
  for (const key of ['time', 'height', 'mean', 'surface', 'travel', 'energy']) {
    near(a[key], b[key]);
  }
  assert.equal(a.velocity.length, b.velocity.length);
  for (const [i, u] of a.velocity.entries()) {
    near(u, b.velocity[i]);
  }
  near(a.tip(2), b.tip(2));
}

function push(run, time, change) {
  const before = run.at(time);
  const event = run.kick(time, change);
  const after = run.at(time);
  assert.equal(after.count, before.count + 1);
  assert.deepEqual(after.last, event);
  near(event.time, time);
  near(event.change, change);
  near(event.work, after.energy - before.energy);
  near(after.supplied, before.supplied + Math.max(0, event.work));
  near(after.removed, before.removed + Math.max(0, -event.work));
  near(event.work, REST * change * (before.velocity[0] + change / 2) / 2);
  near(after.height, before.height);
  near(after.travel, before.travel);
  near(after.tip(2), before.tip(2));
  for (const [i, u] of before.velocity.entries()) {
    near(after.velocity[i], i === 0 ? u + change : u);
  }
  return event.work;
}

// The same positive increment speeds the surface and brakes the first mode.
// Reversing the order gives different intermediate work at the same date.
const run = stripRun(), other = stripRun();
const initial = run.at(target);
const brake = push(run, target, 0.01);
const faster = run.at(target);
assert.ok(brake < 0 && faster.surface > initial.surface && faster.velocity[0] < 0);
const supply = push(other, target, -0.01);
assert.ok(supply > 0 && supply > -brake);
near(push(run, target, -0.01), -brake);
near(push(other, target, 0.01), -supply);
same(run.at(target), initial);
same(run.at(2.5), other.at(2.5));
near(run.at(target).supplied, -brake);
near(other.at(target).supplied, supply);
near(run.at(target).removed, -brake);
near(other.at(target).removed, supply);
assert.ok(other.at(target).supplied > run.at(target).supplied);
near(run.at(target - 0.01).supplied, 0);
console.log('At 1.63 s, work for +10 and −10 mm/s from the same start', brake, supply);

// Seeking leaves the future alone. A rejected edit must also leave it
// intact. A valid edit replaces only events strictly later than its date.
push(run, 2.2, 0.07);
push(run, 3, -0.03);
const saved = run.at(4);
assert.equal(run.at(0).count, 0);
assert.equal(run.at(target).count, 2);
assert.equal(run.at(2.5).count, 3);
assert.equal(run.at(3).count, 4);
for (const [time, change] of [[-1, 0.1], [NaN, 0.1], [1, Infinity], [1, 20]]) {
  assert.throws(() => run.kick(time, change), RangeError);
}
same(saved, run.at(4));
assert.equal(run.events().length, 4);
push(run, target, 0.04);
push(run, 1.9, -0.02);
assert.ok(Math.abs(saved.height - run.at(4).height) > 1e-5);
const record = run.events();
assert.deepEqual(record.map((event) => event.change), [0.01, -0.01, 0.04, -0.02]);
const replay = stripRun(), longer = stripRun({ modes: 128 });
for (const { time, change, work } of record) {
  near(push(replay, time, change), work);
  push(longer, time, change);
}
record.pop();
assert.equal(run.events().length, 4);

// Independent check by superposing the response of each dated increment.
for (const time of [4, 0.3, 1.9, 1.74, target, 0, 2.3]) {
  const p = run.at(time), q = longer.at(time);
  same(p, replay.at(time));
  near(p.supplied, replay.at(time).supplied);
  near(p.removed, replay.at(time).removed);
  near(p.height, q.height, p.tail.height + 2e-12);
  near(p.surface, q.surface, p.tail.surface + 2e-12);
  near(p.travel, q.travel, p.tail.travel + 2e-12);
  const parts = [sealedStrip().at(time)];
  for (const event of run.events()) {
    if (event.time <= time) {
      parts.push(sealedStrip({ height: 0, velocity: [event.change] }).at(time - event.time));
    }
  }
  for (const key of ['height', 'surface', 'travel']) {
    near(p[key], parts.reduce((sum, part) => sum + part[key], 0));
  }
  near(p.tip(2), sinePath(2, p.travel));
}

// Two preparations differ by a multiple of the odd-mode vector
// (0,6,10,−7,−9). It has zero surface value and zero in both half averages.
// The same first-mode impulse has the same work. Look for a sealed crest
// between observations, before making any assumption about discharge.
const rims = [1, -1].map((sign) =>
  stripRun({
    modes: 8,
    height: 0,
    velocity: [0, 0.6 * sign, sign, -0.7 * sign, -0.9 * sign],
  })
);
function checkLaunch() {
  const [a, b] = rims.map((test) => test.at(0));
  for (const key of ['height', 'energy', 'upper', 'lower', 'surface']) {
    near(a[key], b[key]);
  }
  near(a.velocity[0], b.velocity[0]);
}
checkLaunch();
near(push(rims[0], 0, 1.56), push(rims[1], 0, 1.56));
checkLaunch();
const freeboard = CREST - REST;
const peaks = rims.map((test) => {
  const end = test.at(1);
  assert.ok(Math.abs(end.height) + end.tail.height < freeboard);
  return Math.max(...Array.from({ length: 101 }, (_, i) => Math.abs(test.at(i / 100).height)));
});
// Cauchy–Schwarz gives |A'|² ≤ 4 H E₀ Σ(k bⱼ)² between samples.
// Include the extension bound. These floating-point checks sample one
// sealed model and do not enclose numerical roundoff or predict spill.
const weights = Array.from({ length: 8 }, (_, i) => 2 / (W * (2 * i + 1)));
const slope = 2 * Math.sqrt(REST * rims[0].at(0).energy) * Math.hypot(...weights);
assert.ok(peaks[0] + slope / 200 + rims[0].at(1).tail.height < freeboard);
assert.ok(peaks[1] - rims[1].at(1).tail.height > freeboard);
console.log('Sealed peak samples through 1 s (m), freeboard (m)', peaks, freeboard);

// Switch shape at a real event. This independent path control uses one
// pulse of each sine on the first common lobe. The order-two correction
// for f then g includes g' f, and the reverse correction includes f' g.
const x = Math.PI / 3;
const f = 0.2 * Math.sin(x), df = 0.2 * Math.cos(x);
const g = 0.25 * Math.sin(2 * x), dg = 0.5 * Math.cos(2 * x);
for (let eps = 1; eps >= 1 / 64; eps /= 2) {
  const a = (y) => sinePath(y, 0.2 * eps, Math.PI);
  const b = (y) => sinePath(y, 0.25 * eps, Math.PI / 2);
  const common = x + eps * (f + g) + eps ** 2 * (f * df + g * dg) / 2;
  // Two unit durations. Taylor's remainder is at most
  // ε³ T³ (L²M + D M²)/6 for bounds M, L, D on speed and its first two derivatives.
  const bound = eps ** 3 * 8 * (0.5 ** 2 * 0.25 + 0.25 ** 2) / 6;
  near(b(a(x)), common + eps ** 2 * dg * f, bound);
  near(a(b(x)), common + eps ** 2 * df * g, bound);
  if (eps <= 1 / 8) {
    assert.ok(b(a(x)) < a(b(x)));
  }
}

// Cost of one minute at 120 observations and 12 dated kicks per second.
// Report time without prescribing a device-dependent speed.
const busy = stripRun(), start = performance.now();
let energy = busy.at(0).energy;
for (let i = 1; i <= 7200; i++) {
  const time = i / 120;
  if (i % 10 === 0) {
    energy += busy.kick(time, i % 20 === 0 ? 0.003 : -0.003).work;
  }
  const p = busy.at(time);
  assert.ok(p.energy >= 0 && p.energy <= energy + 2e-12);
  assert.ok(Number.isFinite(p.tip(W / 2)));
  energy = p.energy;
}
console.log(
  '720 kicks and 7200 direct readings including checks (ms)',
  Math.round(performance.now() - start),
);
assert.equal(busy.events().length, 720);
assert.equal(busy.at(0).count, 0);
near(busy.at(60).energy, energy);
