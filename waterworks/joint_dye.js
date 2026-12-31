// One common donor for all four horizontal sends, then one vertical move.
// The units match dye.js. h, depth and excess are doubled layer depths.
import { DX, NX, NY } from '../site/freeboard/fluid.js';
import { limited } from './reconstruct.js';

const cells = NX * NY;
const field = (a, n) => a instanceof Float64Array && a.length === n;

// Outgoing fractions l,r,b,t and retained fraction f sum to one. In the
// linear trial, the right send samples c + (f+l) dx, where c is the
// donor mean and dx is half a limited slope. Reflect for the left send.
// Their total correction is f(r-l) dx. Removing this and its y analogue
// from the retained share preserves mass. The retained concentration is
// a convex combination of c and the four opposite edge values c ± dx, c ± dy.
export function jointTransport(dye, s, scratch, linear = false) {
  const { h, depth, excess, x, y, dt } = s;
  if (
    !(field(dye, 2 * cells) && field(scratch, 2 * cells) && dye.buffer !== scratch.buffer &&
      Number.isFinite(dt) && dt > 0)
  ) {
    throw new RangeError('Expected two distinct mass arrays and a positive duration');
  }
  for (const a of [h, depth, excess, x.mass, x.contrast, y.mass, y.contrast]) {
    if (!field(a, cells) || a.buffer === dye.buffer || a.buffer === scratch.buffer) {
      throw new RangeError('Expected independent water and dye fields');
    }
  }
  scratch.fill(0);
  const ratio = dt / DX;
  for (let k = 0; k < cells; k++) {
    const west = k % NX === 0, east = k % NX === NX - 1;
    const north = k < NX, south = k >= cells - NX;
    const H = h[k];
    if (
      !(H > 0 && Number.isFinite(H)) ||
      (east && (x.mass[k] !== 0 || x.contrast[k] !== 0)) ||
      (south && (y.mass[k] !== 0 || y.contrast[k] !== 0))
    ) {
      throw new RangeError('Invalid depth or open horizontal face at cell ' + k);
    }
    for (let i = k; i < 2 * cells; i += cells) {
      const sign = i === k ? 1 : -1;
      const left = west ? 0 : ratio * (x.mass[k - 1] + sign * x.contrast[k - 1]);
      const right = ratio * (x.mass[k] + sign * x.contrast[k]);
      const top = north ? 0 : ratio * (y.mass[k - NX] + sign * y.contrast[k - NX]);
      const bottom = ratio * (y.mass[k] + sign * y.contrast[k]);
      const wet = depth[k] + sign * excess[k];
      const expected = H + left - right + top - bottom;
      if (
        !(wet > 0 && Number.isFinite(wet) &&
          Math.abs(wet - expected) <= 24 * Number.EPSILON * Math.max(H, wet))
      ) {
        throw new RangeError('Inconsistent joint transfer at ' + i);
      }
      const l = Math.max(0, -left) / H, r = Math.max(0, right) / H;
      const t = Math.max(0, -top) / H, b = Math.max(0, bottom) / H;
      const f = 1 - (l + r + t + b);
      if (!(f >= 0 && dye[i] >= 0 && Number.isFinite(dye[i]))) {
        throw new RangeError('Invalid joint donor at ' + i);
      }
      if (!dye[i]) {
        continue;
      }
      // Scale the concentration reconstruction by the donor depth so
      // that all five shares are fractions of mass in mg.
      const m = dye[i];
      const dx = linear && !west && !east
        ? H / 2 * limited(dye[i - 1] / h[k - 1], m / H, dye[i + 1] / h[k + 1])
        : 0;
      const dy = linear && !north && !south
        ? H / 2 * limited(dye[i - NX] / h[k - NX], m / H, dye[i + NX] / h[k + NX])
        : 0;
      scratch[i] += f * (m - (r - l) * dx - (b - t) * dy);
      if (l) {
        scratch[i - 1] += l * (m - (f + r) * dx);
      }
      if (r) {
        scratch[i + 1] += r * (m + (f + l) * dx);
      }
      if (t) {
        scratch[i - NX] += t * (m - (f + b) * dy);
      }
      if (b) {
        scratch[i + NX] += b * (m + (f + t) * dy);
      }
    }
  }
  for (let k = 0; k < cells; k++) {
    const e = excess[k], below = k + cells;
    if (e) {
      const from = e > 0 ? k : below, to = e > 0 ? below : k;
      const moved = scratch[from] * (Math.abs(e) / (depth[k] + Math.abs(e)));
      scratch[from] -= moved;
      scratch[to] += moved;
    }
    if (!(scratch[k] >= 0 && scratch[below] >= 0 && Number.isFinite(scratch[k] + scratch[below]))) {
      throw new RangeError('Invalid dye after joint transfer at cell ' + k);
    }
  }
  dye.set(scratch);
}
