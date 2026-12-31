// Alternative tracer on the ordinary accepted water transfers.
// Advance upper and lower masses in mg, with no explicit diffusivity.
import { DX, NX, NY } from '../site/freeboard/fluid.js';

const cells = NX * NY;
const litres = DX * DX * 500;

// Monotonized central slope in cell units. Zero at an extremum.
// Each endpoint falls between the mean and its neighbour's mean.
export function limited(left, centre, right) {
  if (left < centre && centre < right) {
    return Math.min(2 * (centre - left), 2 * (right - centre), (right - left) / 2);
  }
  if (left > centre && centre > right) {
    return Math.max(2 * (centre - left), 2 * (right - centre), (right - left) / 2);
  }
  return 0;
}

// A donor can lose to both sides at once. Integrate the line over the
// two disjoint departing strips and the interval left between them.
// Concentrations here are scaled by litres per metre of column depth.
export function reconstruct(dye, s, scratch) {
  const { alongX, dt, h, depth, mass, contrast, excess } = s;
  if (
    ![dye, scratch].every((a) => a instanceof Float64Array && a.length === 2 * cells) ||
    dye.buffer === scratch.buffer || typeof alongX !== 'boolean' || !(dt > 0 && Number.isFinite(dt))
  ) {
    throw new RangeError('Expected separate dye and work arrays and a valid sweep');
  }
  for (const field of [h, depth, mass, contrast, excess]) {
    if (
      !(field instanceof Float64Array) || field.length !== cells ||
      field.buffer === dye.buffer || field.buffer === scratch.buffer
    ) {
      throw new RangeError('Expected separate water and dye fields');
    }
  }
  const ratio = dt / DX, stride = alongX ? 1 : NX;
  scratch.fill(0);
  for (let k = 0; k < cells; k++) {
    const start = alongX ? k % NX === 0 : k < NX;
    const end = alongX ? k % NX === NX - 1 : k >= cells - NX;
    if (!(h[k] > 0 && Number.isFinite(h[k]) && depth[k] > Math.abs(excess[k]) && Number.isFinite(depth[k]))) {
      throw new RangeError('Invalid sweep depth at cell ' + k);
    }
    if (end && (mass[k] !== 0 || contrast[k] !== 0)) {
      throw new RangeError('Horizontal transfer through wall at cell ' + k);
    }
    for (let i = k; i <= k + cells; i += cells) {
      const sign = i === k ? 1 : -1;
      const left = start ? 0 : ratio * (mass[k - stride] + sign * contrast[k - stride]);
      const right = ratio * (mass[k] + sign * contrast[k]);
      const l = Math.max(0, -left), r = Math.max(0, right);
      const stay = h[k] - (l + r);
      if (!(stay >= 0)) {
        throw new RangeError('Overspent donor in half-column ' + i);
      }
      const wet = depth[k] + sign * excess[k];
      const tolerance = 16 * Number.EPSILON * Math.max(h[k], wet);
      if (!Number.isFinite(wet) || Math.abs(h[k] + (left - right) - wet) > tolerance) {
        throw new RangeError('Inconsistent water transfer in half-column ' + i);
      }
      if (!(Number.isFinite(dye[i]) && dye[i] >= 0)) {
        throw new RangeError('Invalid dye mass in half-column ' + i);
      }
      if (l + r === 0) {
        scratch[i] += dye[i];
        continue;
      }
      const c = dye[i] / h[k];
      const half = start || end ? 0 : limited(
        dye[i - stride] / h[k - stride],
        c,
        dye[i + stride] / h[k + stride],
      ) / 2;
      if (l) {
        scratch[i - stride] += l * (c - half * (1 - l / h[k]));
      }
      if (r) {
        scratch[i + stride] += r * (c + half * (1 - r / h[k]));
      }
      scratch[i] += stay * (c + half * ((l - r) / h[k]));
    }
  }

  // Report the signed decrease of the cell-averaged second moment.
  // Reconstruction can reveal contrast, so horizontal may be negative.
  let horizontal = 0, exchange = 0;
  for (let k = 0; k < cells; k++) {
    const H = depth[k], e = excess[k];
    for (let i = k; i <= k + cells; i += cells) {
      const wet = i === k ? H + e : H - e;
      horizontal += dye[i] * (dye[i] / h[k]) - scratch[i] * (scratch[i] / wet);
    }
    if (e) {
      // Same equalization as in the ordinary tracer, after both faces.
      const from = e > 0 ? k : k + cells, to = e > 0 ? k + cells : k;
      const v = Math.abs(e), thick = H + v, thin = H - v;
      const delta = scratch[from] / thick - scratch[to] / thin;
      exchange += v * (thin / H) * delta ** 2;
      const moved = scratch[from] * (v / thick);
      scratch[from] -= moved;
      scratch[to] += moved;
    }
    if (!(scratch[k] >= 0 && scratch[k + cells] >= 0)) {
      throw new RangeError('Invalid reconstructed mass in cell ' + k);
    }
  }
  if (!Number.isFinite(horizontal) || !Number.isFinite(exchange)) {
    throw new RangeError('Invalid dye second moment');
  }
  dye.set(scratch);
  return { horizontal: horizontal / litres, exchange: exchange / litres };
}
