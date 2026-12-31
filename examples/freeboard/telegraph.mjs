// node examples/freeboard/telegraph.mjs
// One odd depth mode and all horizontal frequencies. Independent comparator
// in the time domain for the wall law through its first reflected pulse.
import assert from 'node:assert/strict';
import { openStrip } from '../../site/freeboard/wall.js';

const { abs, cos, exp, max, PI, sin, sqrt } = Math;
const g = 9.81, depth = 1.12, width = 5, rim = 0.12, velocity = 0.9;
const c = sqrt(8 * g * depth) / PI, a = 0.09 / 2, delay = 2 * width / c;
const omega = sqrt((PI * c / width) ** 2 - a ** 2), duration = 5;
const sealed = (t) => 2 * depth * velocity / (width * omega) * exp(-a * t) * sin(omega * t);
const factor = sqrt(g) * (2 / 3) ** 1.5;
const flux = (head) => factor * max(0, head) ** 1.5;

// For a path with travel time τ the impulse at τ weighs exp(−aτ)/c.
// Its density behind the front is exp(−at) a/c [I₀(aρ)+t I₁(aρ)/ρ],
// ρ²=t²−τ². Use both series at ρ=0 as well. Here aρ < 1/4.
function tail(t, tau) {
  const z = (t - tau) * (t + tau) * a * a / 4;
  let term = 1, i0 = 1, scaled = 1;
  for (let j = 1; j <= 10; j++) {
    term *= z / (j * j);
    i0 += term;
    scaled += term / (j + 1);
  }
  const weight = exp(-a * t) * a, ratio = a * scaled / 2;
  return { height: weight * (i0 + t * ratio) / c, flow: weight * tau * ratio };
}

// Trapezoids for each smooth tail, aligning the delayed front to a whole
// number of reference intervals. The initial flux vanishes. Make the
// coefficient of the present release explicit in the scalar solve.
function reference(intervals, reflect = true) {
  const dt = delay / intervals, steps = Math.ceil(duration / dt);
  assert.ok(steps < 2 * intervals);
  const values = () => new Float64Array(steps + 1);
  const direct = values(), back = values(), q = values();
  const height = values(), returnDrop = values(), volume = values();
  for (let j = 0; j <= steps; j++) {
    direct[j] = dt * tail(j * dt, 0).height;
    if (j <= steps - intervals) {
      back[j] = 2 * dt * tail(delay + j * dt, delay).height;
    }
  }
  direct[0] = 1 / c + direct[0] / 2;
  back[0] = 2 * exp(-a * delay) / c + back[0] / 2;
  for (let i = 1; i <= steps; i++) {
    let past = 0, returned = 0;
    for (let j = 1; j < i; j++) {
      past += direct[j] * q[i - j];
    }
    if (reflect) {
      for (let j = 0; j < i - intervals; j++) {
        returned += back[j] * q[i - intervals - j];
      }
    }
    returnDrop[i] = returned;
    const available = sealed(i * dt) - past - returned;
    // Newton from above on the square root of the excess after discharge.
    const head = max(0, available - rim);
    let u = sqrt(head);
    for (let j = 0; j < 8 && u > 0; j++) {
      const x = factor * direct[0] * u;
      u -= (u * u * (1 + x) - head) / (u * (2 + 3 * x));
    }
    q[i] = factor * u ** 3;
    height[i] = available - direct[0] * q[i];
    volume[i] = volume[i - 1] + dt * (q[i - 1] + q[i]) / 2;
  }
  function at(t) {
    const i = Math.floor(t / dt), w = t / dt - i;
    const read = (row) => row[i] + w * (row[i + 1] - row[i]);
    return { height: read(height), q: read(q), returnDrop: read(returnDrop), volume: read(volume) };
  }

  // At mid-strip the first three possible paths arrive at one, three
  // and five quarters of the round trip. Only flux changes reflection sign.
  function middle(t) {
    let elevation = 0;
    let flow = 2 * depth * velocity / PI * exp(-a * t) * (cos(omega * t) - a / omega * sin(omega * t));
    for (const m of [1, 3, 5]) {
      const tau = m * delay / 4, end = t - tau, sign = m === 3 ? -1 : 1;
      if (end <= 0) {
        continue;
      }
      const atom = exp(-a * tau) * at(end).q;
      elevation -= atom / c;
      flow += sign * atom;
      for (let i = 0; i * dt < end; i++) {
        const span = Math.min(dt, end - i * dt), s = i * dt + span / 2;
        const value = tail(t - s, tau), amount = at(s).q * span;
        elevation -= amount * value.height;
        flow += sign * amount * value.flow;
      }
    }
    return { height: elevation, flux: flow };
  }
  return { at, middle };
}

const sampleHz = 60;
function runAt(hz) {
  return openStrip({ height: 0, velocity: [velocity], modes: 1, rim, step: 1 / hz, steps: duration * hz });
}

const keys = ['height', 'q', 'returnDrop', 'volume'];
function errors(at, reference) {
  const worst = { height: 0, q: 0, returnDrop: 0, volume: 0 };
  for (let i = 0; i <= duration * sampleHz; i++) {
    const t = i / sampleHz, p = at(t), q = reference(t);
    for (const key of keys) {
      worst[key] = max(worst[key], abs(p[key] - q[key]));
    }
  }
  return worst;
}

const { at: compare, middle } = reference(8192);
const coarse = reference(4096).at, missing = reference(2048, false).at;
const refinement = errors(coarse, compare);
for (const key of keys) {
  assert.ok(refinement[key] < 3e-7);
}
assert.ok(abs(missing(0.8).q - compare(0.8).q) < 1e-6);
assert.ok(missing(3.75).q > 0.0002 && compare(3.75).height < rim - 0.0001);
assert.ok(missing(4.2).q > 1.8 * compare(4.2).q);
console.log('4.2 s discharge with and without the reflected signal (m²/s)', compare(4.2).q, missing(4.2).q);

const report = [];
const midpoints = Array.from({ length: duration * 20 + 1 }, (_, i) => middle(i / 20));
for (const hz of [60, 120, 240, 480]) {
  const run = runAt(hz), { step, steps } = run;
  const at = (time) => run.at(Math.round(time * hz));
  assert.ok(abs(run.roundTrip - delay) < 1e-12);
  // echo reports the atom of the continuous model. The finite-step
  // quadrature changes its weight and interpolates the delayed release.
  assert.ok(abs(run.front - 2 * exp(-a * delay) / c) < 1e-12);
  assert.ok(at(3.75).height < rim && at(4.2).q > 0.01);
  const closed = run.station(0), outlet = run.station(width);
  let released = 0, previous = 0;
  for (let i = 0; i <= steps; i++) {
    const p = run.at(i);
    assert.ok(abs(p.time - i * step) < 1e-12);
    assert.ok(abs(p.sealed - sealed(p.time)) < 1e-11);
    assert.ok(abs(p.q - flux(p.height - rim)) < 1e-11);
    assert.ok(abs(closed(i).flux) < 1e-11);
    assert.ok(abs(outlet(i).flux - p.q) < 1e-11);
    assert.ok(abs(outlet(i).height - p.height) < 1e-11);
    assert.ok(p.q >= 0 && p.returnDrop >= -1e-12);
    assert.ok(p.height <= p.sealed - p.returnDrop - p.q / c + 1e-11);
    released += step * (previous + p.q) / 2;
    assert.ok(abs(p.volume - released) < 1e-11);
    previous = p.q;
  }
  const station = run.station(width / 2);
  let midHeight = 0, midFlux = 0;
  for (const [i, direct] of midpoints.entries()) {
    const test = station(i * hz / 20);
    midHeight = max(midHeight, abs(test.height - direct.height));
    midFlux = max(midFlux, abs(test.flux - direct.flux));
  }
  report.push({ hz, ...errors(at, compare), midHeight, midFlux });
}
for (const key of [...keys, 'midHeight', 'midFlux']) {
  const tolerance = key === 'midFlux' ? 6e-6 : 2e-6;
  assert.ok(report.at(-1)[key] < tolerance && report.at(-1)[key] < report[0][key] / 3);
}
console.log('Largest sampled differences in elevation (m), flux (m²/s) and volume (m²)');
console.table(report.map(({ hz, ...row }) => ({
  hz,
  ...Object.fromEntries(Object.entries(row).map(([key, value]) => [key, value.toExponential(3)])),
})));

// Integrate the actual station reconstructions in space. The fractional
// delay changes polynomial pieces whenever a ray travels one more sample
// interval. Fold the travel distances at both walls before applying Gauss.
function inventory(hz) {
  const run = runAt(hz), { step, steps } = run;
  const cuts = [0, width];
  for (let i = 1; i <= steps; i++) {
    cuts.push(abs(width - (i * c * step) % (2 * width)));
  }
  cuts.sort((x, y) => x - y);
  const dates = [0.8, 1.5, 3.75, 4.2, 5].map((t) => Math.round(t * hz));
  const totals = new Float64Array(dates.length);
  for (let j = 1; j < cuts.length; j++) {
    const mid = (cuts[j] + cuts[j - 1]) / 2, half = (cuts[j] - cuts[j - 1]) / 2;
    for (const node of [-sqrt(0.6), 0, sqrt(0.6)]) {
      const read = run.station(mid + half * node);
      for (const [i, date] of dates.entries()) {
        totals[i] += half * (node === 0 ? 8 : 5) / 9 * read(date).drop;
      }
    }
  }
  const errors = totals.map((value, i) => abs(value - run.at(dates[i]).volume));
  return max(...errors);
}

const volumeError = max(inventory(20), inventory(40));
assert.ok(volumeError < 1e-11);
console.log('Largest sampled difference between integrated drop and discharged volume (m²)', volumeError);
