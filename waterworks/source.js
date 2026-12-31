// A weight is the fraction of one donor's water reaching the selected
// exits on a fixed history. The upper cells come first, then the lower.
import { DX, firstLane, lengthOf, NX, NY, rimCell } from '../site/freeboard/fluid.js';
import { run } from './pool.js';

const cells = NX * NY;
const wall = [];
for (let side = 0; side < 4; side++) {
  for (let lane = 0; lane < lengthOf(side); lane++) {
    wall[firstLane(side) + lane] = rimCell(side, lane);
  }
}

// Copy only three signed fractions before the sweep buffers are reused.
// A positive face fraction goes from k to k + stride.
export function captureSweep({ alongX, dt, h, depth, mass, contrast, excess }) {
  if (
    typeof alongX !== 'boolean' || !Number.isFinite(dt) || dt <= 0 ||
    ![h, depth, mass, contrast, excess].every((a) => a instanceof Float64Array && a.length === cells)
  ) {
    throw new TypeError('Expected an accepted Freeboard sweep');
  }
  const stride = alongX ? 1 : NX, ratio = dt / DX;
  const face = new Float64Array(2 * cells), exchange = new Float64Array(cells);
  for (let k = 0; k < cells; k++) {
    const e = excess[k];
    if (!(h[k] > 0 && Number.isFinite(h[k]) && depth[k] > Math.abs(e) && Number.isFinite(depth[k]))) {
      throw new RangeError('Invalid layer depths at cell ' + k);
    }
    if ((alongX ? (k + 1) % NX === 0 : k + NX >= cells) && (mass[k] !== 0 || contrast[k] !== 0)) {
      throw new RangeError('Transfer through a mirrored face at cell ' + k);
    }
    // Positive excess moves water from the upper half to the lower half.
    exchange[k] = e / (depth[k] + Math.abs(e));
    const prev = k >= stride ? mass[k - stride] : 0;
    const shear = k >= stride ? contrast[k - stride] : 0;
    for (let offset = 0; offset <= cells; offset += cells) {
      const i = offset + k;
      const sign = offset === 0 ? 1 : -1;
      const left = ratio * (prev + sign * shear);
      const right = ratio * (mass[k] + sign * contrast[k]);
      if (!(Math.max(0, -left) + Math.max(0, right) <= h[k])) {
        throw new RangeError('Overspent donor in half-column ' + i);
      }
      const wet = depth[k] + sign * e;
      const tolerance = 16 * Number.EPSILON * Math.max(wet, h[k]);
      if (!Number.isFinite(wet) || Math.abs(h[k] + (left - right) - wet) > tolerance) {
        throw new RangeError('Inconsistent water transfer in half-column ' + i);
      }
      face[i] = right / h[right < 0 ? k + stride : k];
    }
  }
  return { face, exchange, stride };
}

// Both faces of a corner see one upper layer before one refill. An
// unselected exit still removes water and changes the next reading.
export function captureExits(sends, time, select) {
  const columns = new Map(), seen = new Set();
  for (const send of sends) {
    const { cell, depth, face, volume } = send;
    if (
      !Number.isInteger(face) || !Number.isInteger(cell) || wall[face] !== cell || seen.has(face) ||
      !(depth > 0 && volume > 0 && Number.isFinite(depth) && Number.isFinite(volume))
    ) {
      throw new RangeError('Invalid or repeated send at face ' + face);
    }
    seen.add(face);
    const row = columns.get(cell) ?? { cell, depth, lost: 0, selected: 0 };
    row.lost += volume;
    if (depth !== row.depth || row.lost > depth * (DX * DX) / 2) {
      throw new RangeError('Inconsistent releases at cell ' + cell);
    }
    const keep = select(send, time);
    if (typeof keep !== 'boolean') {
      throw new TypeError('Select each exit with a boolean');
    }
    if (keep) {
      row.selected += volume;
    }
    columns.set(cell, row);
  }
  return { exits: [...columns.values()] };
}

// Apply Pᵀ in reverse order, mutating weights. A selected send has
// terminal weight one. The caller supplies terminal weights for water
// left in the pool, usually zero. Keep the transfer list chronological.
export function reverse(weights, transfers, scratch = new Float64Array(2 * cells)) {
  if (
    ![weights, scratch].every((a) => a instanceof Float64Array && a.length === 2 * cells) ||
    scratch.buffer === weights.buffer
  ) {
    throw new TypeError('Expected separate weight and scratch fields for both layers');
  }
  for (let i = transfers.length - 1; i >= 0; i--) {
    const { exits, face, exchange, stride } = transfers[i];
    if (exits) {
      for (const { cell, depth, lost, selected } of exits) {
        const upper = weights[cell], lower = weights[cell + cells];
        const half = depth * (DX * DX) / 2;
        weights[cell + cells] = lower + 0.5 * (lost / half) * (upper - lower);
        weights[cell] = selected / half + (1 - lost / half) * upper;
      }
      continue;
    }
    // Reverse equalization first. Every face must then read the same
    // provisional weights, including when two neighbours share a donor.
    for (let k = 0; k < cells; k++) {
      const upper = weights[k], lower = weights[k + cells], e = exchange[k];
      scratch[k] = upper + Math.max(0, e) * (lower - upper);
      scratch[k + cells] = lower + Math.min(0, e) * (lower - upper);
    }
    weights.set(scratch);
    for (let k = 0; k < face.length; k++) {
      const f = face[k];
      if (f !== 0) {
        weights[f > 0 ? k : k + stride] += f * (scratch[k + stride] - scratch[k]);
      }
    }
  }
  return weights;
}

// select(send, absoluteSeconds) must be a pure predicate. Visit blocks
// latest first, replaying ordinary water forward from checkpoints.
// For a live gate supply its recorded settings on this history.
export function sources(water, options, select, blockTicks = 8) {
  const allowed = ['start', 'hz', 'xFirst', 'end', 'budget', 'crest', 'settings'];
  if (Object.keys(options).some((key) => !allowed.includes(key))) {
    throw new TypeError('Source weights require fixed water and recorded rim settings');
  }
  const { start = water.tick, end, budget = end - start, crest, settings = [] } = options;
  if (
    !Number.isSafeInteger(end) || end < start || !Number.isSafeInteger(blockTicks) || blockTicks < 1 ||
    !Number.isSafeInteger(budget) || budget < end - start
  ) {
    throw new RangeError('Choose a positive block size and a budget covering the requested interval');
  }
  if (typeof select !== 'function' || !Array.isArray(settings)) {
    throw new TypeError('Expected an exit predicate and an array of settings');
  }
  const weights = new Float64Array(2 * cells), scratch = new Float64Array(2 * cells);
  // Apply any explicit changes of clock or first sweep only at launch.
  const initial = run(water, { ...options, end: start }).water;
  function replay(from, stop, observer) {
    const trial = run(from, { end: stop, crest, settings, ...observer });
    if (!trial.reached) {
      throw new Error('Cannot trace an incomplete release');
    }
    return trial.water;
  }
  function visit(from, until) {
    if (until - from.tick <= blockTicks) {
      const transfers = [];
      replay(from, until, {
        afterSweep(s) {
          transfers.push(captureSweep(s));
        },
        afterExits(sends, time) {
          if (sends.length) {
            transfers.push(captureExits(sends, time, select));
          }
        },
      });
      reverse(weights, transfers, scratch);
      return;
    }
    // Keep at most three extra water snapshots per level. Bound the
    // solver's ordinary records even while locating a distant cut.
    const span = blockTicks * Math.ceil((until - from.tick) / blockTicks / 4);
    const cuts = [from];
    let here = from;
    while (until - here.tick > span) {
      const next = here.tick + span;
      while (here.tick < next) {
        here = replay(here, here.tick + blockTicks);
      }
      cuts.push(here);
    }
    for (let i = cuts.length - 1; i >= 0; i--) {
      visit(cuts[i], i + 1 < cuts.length ? cuts[i + 1].tick : until);
    }
  }
  visit(initial, end);
  return weights;
}
