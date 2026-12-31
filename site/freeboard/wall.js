// Linear strip with one open end. Generate the response to a dated
// release directly. Only the weir supplies successive unknowns.
// See examples/freeboard/wall.md for the measure and the time quadrature.
import { REST as H, RIM, W } from './dimensions.js';
import { G, mixing } from './fluid.js';
import { depthWeight, outfall, stripDecay, wallLevel, wallReturn } from './reading.js';
import { sealedStrip } from './sealed.js';

const { abs, cos, exp, floor, max, PI, sin, sqrt } = Math;

// B(s) = a / sqrt(1-R), a = 1/c, R = sum p_j d_j/(s+d_j).
// Substitute s = (1-z)/step. Use 2(1-R) B' = R' B to read
// the coefficients without sampling or truncating horizontal modes.
function response(modes, step, count) {
  const weights = new Float64Array(modes);
  let total = 0, moment = 0;
  const rates = new Float64Array(modes);
  for (let i = 0; i < modes; i++) {
    const j = 2 * i + 1, b = depthWeight(j * PI / 2, 1);
    weights[i] = 2 * G * H * b * b;
    rates[i] = stripDecay(mixing / (H * H), j);
    total += weights[i];
    moment += weights[i] * rates[i];
  }
  const c = sqrt(total), a = 1 / c;
  const r = new Float64Array(count);
  for (let i = 0; i < modes; i++) {
    const scale = 1 / (1 + step * rates[i]);
    let term = weights[i] / total * step * rates[i] * scale;
    for (let k = 0; k < count; k++) {
      r[k] += term;
      term *= scale;
    }
  }
  const b = new Float64Array(count);
  b[0] = a / sqrt(1 - r[0]);
  for (let k = 1; k < count; k++) {
    let sum = 0;
    for (let j = 1; j <= k; j++) {
      sum += (k - j / 2) * r[j] * b[k - j];
    }
    b[k] = sum / (k * (1 - r[0]));
  }
  // Keep the travel time distance/c outside the quadrature. For the
  // remaining factor exp(-distance*s*(B-a)), differentiate the exponential.
  const log = new Float64Array(count);
  const excess = a * r[0] / (sqrt(1 - r[0]) * (1 + sqrt(1 - r[0])));
  log[0] = -excess / step;
  for (let k = 1; k < count; k++) {
    log[k] = k * ((k === 1 ? excess : b[k - 1]) - b[k]) / step;
  }

  function path(distance) {
    const delay = distance * a / step;
    const shift = floor(delay), fraction = delay - shift;
    const size = max(0, count - shift);
    const flow = new Float64Array(size), memory = new Float64Array(size);
    if (size > 0) {
      flow[0] = exp(distance * log[0]);
      memory[0] = excess * flow[0];
    }
    for (let k = 1; k < size; k++) {
      let value = 0, level = 0;
      for (let j = 1; j <= k; j++) {
        value += log[j] * flow[k - j];
        level += b[j] * flow[k - j];
      }
      flow[k] = distance * value / k;
      memory[k] = level + excess * flow[k];
    }
    return { shift, fraction, flow, memory };
  }
  const density = moment / (2 * c ** 3);
  const local = new Float64Array(count);
  local[0] = a + excess / 2;
  for (let k = 1; k < count; k++) {
    local[k] = ((k === 1 ? excess : b[k - 1]) + b[k]) / 2;
  }
  // Masses at the leading edge of the first return, before interpolation.
  // The finite-step approximation can retain a much larger atom.
  const front = 2 * a * exp(-2 * W * density);
  const gridFront = 2 * a * exp(2 * W * log[0]);
  return { c, direct: a, local, path, front, gridFront };
}

// With V the integral of piecewise linear discharge, a ray's drop
// is minus the distance derivative of its transported V. Thus the
// memory part multiplies the mean discharge over the preceding step.
// At a fractional delay that mean involves three adjacent samples.
function addPath(loss, flux, sign, a, { shift, fraction, flow, memory }) {
  const right = 1 - fraction;
  const newest = right * right / 2, oldest = fraction * fraction / 2;
  for (let j = 0; j < flow.length; j++) {
    const k = shift + j;
    const current = right * flow[j], previous = fraction * flow[j];
    if (flux) {
      flux[k] += sign * current;
    }
    loss[k] += a * current + newest * memory[j];
    if (k + 1 < loss.length) {
      if (flux) {
        flux[k + 1] += sign * previous;
      }
      loss[k + 1] += a * previous + (1 - newest - oldest) * memory[j];
    }
    if (k + 2 < loss.length) {
      loss[k + 2] += oldest * memory[j];
    }
  }
}

function past(weights, release, i) {
  let sum = 0;
  for (let j = 1; j <= i; j++) {
    sum += weights[j] * release[i - j];
  }
  return sum;
}

// q = outfall(G, [head − weight q]₊). Only the coefficient of the
// current discharge enters here. The caller supplies the available head.
export function solveDischarge(head, weight) {
  if (head <= 0) {
    return 0;
  }
  let lo = 0, hi = outfall(G, head);
  for (let i = 0; i < 54; i++) {
    const q = 0.5 * (lo + hi);
    if (q < outfall(G, max(0, head - weight * q))) {
      lo = q;
    } else {
      hi = q;
    }
  }
  return 0.5 * (lo + hi);
}

// Times are integer multiples of step in seconds. The caller can visit
// the samples in any order once the scalar history has been computed.
export function openStrip({
  height = 0,
  velocity = [1.56, -0.6, -1, 0.7, 0.9],
  modes = 64,
  step = 1 / 240,
  steps = 1200,
  rim = RIM,
} = {}) {
  if (
    !(Number.isFinite(step) && step >= 1e-8 && step <= 0.1 && Number.isInteger(steps) && steps >= 1 &&
      steps <= 8192 && steps * step <= 24)
  ) {
    throw new RangeError('Use 1 to 8192 steps of 10 ns to 0.1 s, up to 24 s');
  }
  if (!(Number.isFinite(rim) && rim >= 0 && -height <= rim)) {
    throw new RangeError('Choose a finite nonnegative rim with no initial excess');
  }
  const launch = sealedStrip({ height, velocity, modes });
  const count = steps + 1;
  const { c, direct, local, path, front, gridFront } = response(modes, step, count);
  const roundTrip = 2 * W / c;
  const returns = new Float64Array(count);
  for (let m = 1; m * roundTrip <= steps * step; m++) {
    const ray = path(2 * m * W);
    addPath(returns, null, 0, direct, ray);
  }
  for (let i = 0; i < count; i++) {
    returns[i] *= 2;
  }

  const release = new Float64Array(count);
  const meanFlux = new Float64Array(count);
  const rows = [];
  let volume = 0;
  for (let i = 0; i < count; i++) {
    const time = i * step;
    const wave = launch.at(time);
    const sealed = i === 0 ? -height : -wave.height;
    meanFlux[i] = H * wave.mean;
    const returnDrop = past(returns, release, i);
    const old = past(local, release, i);
    const before = sealed - old - returnDrop;
    const q = solveDischarge(before - rim, local[0]);
    release[i] = q;
    if (i > 0) {
      volume += step * (release[i - 1] + q) / 2;
    }
    const incoming = c * (before - (local[0] - direct) * q);
    const level = wallLevel(c, incoming, q);
    const memoryDrop = old + (local[0] - direct) * q;
    rows.push({
      time,
      sealed,
      height: level,
      q,
      volume,
      incoming,
      reflected: wallReturn(incoming, q),
      directDrop: direct * q,
      memoryDrop,
      returnDrop,
      // Read the ratio without subtracting two nearly equal surfaces.
      dropPerFlux: q > 0 ? direct + (memoryDrop + returnDrop) / q : null,
      withoutPresent: outfall(G, max(0, incoming / c - rim)),
      residual: abs(q - outfall(G, max(0, level - rim))),
    });
  }

  function at(i) {
    if (!Number.isInteger(i) || i < 0 || i >= count) {
      throw new RangeError('Sample index outside the strip history');
    }
    return { ...rows[i] };
  }

  // Reconstruct elevation and depth-integrated flux anywhere, with
  // both signs of the reflected flux. No interior state is advanced.
  function station(x) {
    if (!(Number.isFinite(x) && x >= 0 && x <= W)) {
      throw new RangeError('Station outside the strip');
    }
    const loss = new Float64Array(count), flow = new Float64Array(count);
    for (const sign of [1, -1]) {
      for (let m = 0;; m++) {
        const distance = W - sign * x + 2 * m * W;
        if (distance > c * steps * step) {
          break;
        }
        const ray = path(distance);
        addPath(loss, flow, sign, direct, ray);
      }
    }
    return (i) => {
      const { time, q, sealed } = at(i);
      const phase = PI * x / W;
      const drop = past(loss, release, i) + loss[0] * q;
      const launchFlow = x === 0 || x === W ? 0 : meanFlux[i] * sin(phase);
      return {
        time,
        height: -sealed * cos(phase) - drop,
        flux: launchFlow + past(flow, release, i) + flow[0] * q,
        drop,
      };
    };
  }

  // Response to prescribed signed releases, independent of the launch.
  // Copies permit destructive tests without changing this history.
  function weights() {
    return local.map((v, j) => v + returns[j]);
  }

  return { c, direct, front, gridFront, roundTrip, step, steps, modes, rim, at, station, weights };
}
