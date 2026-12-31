// The first grid holds upper masses in mg, the second lower masses.
// All mixing losses measure the decrease of sum(V*c²) in mg²/L.
import { DX, firstLane, lengthOf, NX, NY, rimCell } from '../site/freeboard/fluid.js';

const cells = NX * NY, area = DX * DX;
const litres = 500 * area; // litres in a half-column per metre of total depth
const faces = [];
for (let side = 0; side < 4; side++) {
  for (let lane = 0; lane < lengthOf(side); lane++) {
    faces[firstLane(side) + lane] = rimCell(side, lane);
  }
}

function checkDye(dye) {
  if (!(dye instanceof Float64Array) || dye.length !== 2 * cells) {
    throw new RangeError('Expected one mass per half-column');
  }
}

function checkMass(mass, i) {
  if (!(mass >= 0 && Number.isFinite(mass))) {
    throw new RangeError(`Invalid dye mass in half-column ${i}`);
  }
}

// An accepted sweep restores equal halves after horizontal transport.
// Commit only once every donor and both mixing budgets have passed.
export function transport(dye, s, scratch) {
  checkDye(dye);
  checkDye(scratch);
  const { alongX, dt, h, depth, mass, contrast, excess } = s;
  if (
    dye.buffer === scratch.buffer || typeof alongX !== 'boolean' ||
    !(dt > 0 && Number.isFinite(dt))
  ) {
    throw new RangeError('Expected a distinct work array and a valid sweep');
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
  let horizontal = 0, exchange = 0;
  for (let k = 0; k < cells; k++) {
    const start = alongX ? k % NX === 0 : k < NX;
    const end = alongX ? k % NX === NX - 1 : k >= cells - NX;
    if (
      !(h[k] > 0 && Number.isFinite(h[k]) && Number.isFinite(depth[k]) &&
        Number.isFinite(excess[k]))
    ) {
      throw new RangeError(`Invalid sweep depth in cell ${k}`);
    }
    if (end && (mass[k] !== 0 || contrast[k] !== 0)) {
      throw new RangeError(`Horizontal transfer through wall at cell ${k}`);
    }
    const m = start ? 0 : mass[k - stride], c = start ? 0 : contrast[k - stride];
    const H = depth[k], e = excess[k];
    // Work in twice the layer depths. Both exits share a donor
    // budget. Gather only from the masses at the start of the sweep.
    for (let i = k; i <= k + cells; i += cells) {
      const upper = i === k;
      const left = ratio * (upper ? m + c : m - c);
      const right = ratio * (upper ? mass[k] + contrast[k] : mass[k] - contrast[k]);
      const wet = upper ? H + e : H - e;
      checkMass(dye[i], i);
      const outgoing = Math.max(0, right) + Math.max(0, -left);
      const stay = h[k] - outgoing;
      if (!(stay >= 0)) {
        throw new RangeError(`Overspent donor in half-column ${i}`);
      }
      const a = Math.max(0, left), b = Math.max(0, -right);
      const tolerance = 16 * Number.EPSILON * Math.max(h[k], wet);
      if (
        !(wet > 0 && Number.isFinite(wet) &&
          Math.abs(stay + a + b - wet) <= tolerance)
      ) {
        throw new RangeError(`Inconsistent water transfer in half-column ${i}`);
      }
      let provisional = dye[i] * (stay / h[k]);
      if (a) {
        provisional += dye[i - stride] * (a / h[k - stride]);
      }
      if (b) {
        provisional += dye[i + stride] * (b / h[k + stride]);
      }
      scratch[i] = provisional;
      if (!(a || b) || !provisional) {
        continue;
      }

      // Within this sum concentrations are scaled by litres. Sum the
      // nonnegative losses directly to avoid subtracting two large moments.
      const mean = provisional / wet;
      let loss = stay * (dye[i] / h[k] - mean) ** 2;
      if (a) {
        loss += a * (dye[i - stride] / h[k - stride] - mean) ** 2;
      }
      if (b) {
        loss += b * (dye[i + stride] / h[k + stride] - mean) ** 2;
      }
      horizontal += loss;
    }
    // The thinner layer receives |e| at the thicker layer's mean.
    // Mixing volumes a and b costs a*b/(a+b) times the squared jump.
    if (e) {
      const from = e > 0 ? k : k + cells, to = e > 0 ? k + cells : k;
      const v = Math.abs(e), thick = H + v, thin = H - v;
      const delta = scratch[from] / thick - scratch[to] / thin;
      exchange += v * (thin / H) * delta ** 2;
      const moved = scratch[from] * (v / thick);
      scratch[from] -= moved;
      scratch[to] += moved;
    }
    checkMass(scratch[k], k);
    checkMass(scratch[k + cells], k + cells);
  }
  if (!Number.isFinite((horizontal + exchange) / litres)) {
    throw new RangeError('Invalid sweep mixing loss');
  }
  dye.set(scratch);
  return { horizontal: horizontal / litres, exchange: exchange / litres };
}

// A corner has two exit bins and one upper donor. Read both sends at
// the same pre-spill concentration, then refill half the total from below.
export function discharge(dye, sends) {
  checkDye(dye);
  if (!Array.isArray(sends)) {
    throw new TypeError('Expected an array of outlet sends');
  }
  const recovered = new Float64Array(sends.length);
  if (!sends.length) {
    return { recovered, refill: 0 };
  }
  const columns = new Map(), seen = new Set();
  for (let i = 0; i < sends.length; i++) {
    const { face, cell, volume, depth } = sends[i];
    if (
      !Number.isInteger(face) || !Number.isInteger(cell) || faces[face] !== cell || seen.has(face) ||
      !(depth > 0 && Number.isFinite(depth) && volume > 0 && Number.isFinite(volume))
    ) {
      throw new RangeError(`Invalid send at face ${face}`);
    }
    seen.add(face);
    const column = columns.get(cell) ?? { depth, lost: 0 };
    column.lost += volume;
    const half = depth * area / 2;
    if (column.depth !== depth || column.lost > half) {
      throw new RangeError(`Inconsistent or overspent spill at cell ${cell}`);
    }
    columns.set(cell, column);
    recovered[i] = dye[cell] * (volume / half);
  }

  let refill = 0;
  for (const [k, column] of columns) {
    const { depth, lost } = column;
    const half = depth * area / 2, stay = half - lost;
    const upper = dye[k], lower = dye[k + cells];
    checkMass(upper, k);
    checkMass(lower, k + cells);
    const moved = lower * (lost / (2 * half));
    column.upper = upper * (stay / half) + moved;
    column.lower = lower - moved;
    checkMass(column.upper, k);
    const delta = (upper - lower) / half;
    refill += stay * (lost / (2 * half - lost)) * delta ** 2 / 1000;
  }
  if (!Number.isFinite(refill)) {
    throw new RangeError('Invalid refill mixing loss');
  }
  for (const [k, column] of columns) {
    dye[k] = column.upper;
    dye[k + cells] = column.lower;
  }
  return { recovered, refill };
}
