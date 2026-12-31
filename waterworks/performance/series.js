// A selected send reads the upper half. Count changes of half on the
// way there. Horizontal travel has degree zero, and every equalization
// supplies at most one factor of z. All fractions belong to fixed water.
import { DX, NX, NY } from '../../site/freeboard/fluid.js';

const cells = NX * NY, size = 2 * cells;

// Subtract the larger departure first. When it is at least 1/2 the
// first subtraction is exact, even for a donor on the spending limit.
function retained(left, right) {
  return (1 - Math.max(left, right)) - Math.min(left, right);
}

export function checkedSweep({ face, exchange, stride, exits }) {
  if (
    exits !== undefined || (stride !== 1 && stride !== NX) ||
    !(face instanceof Float64Array && exchange instanceof Float64Array)
  ) {
    throw new TypeError('Expected a captured sweep');
  }
  // Validate the snapshot itself. A caller can override slice() or
  // supply a view backed by shared storage.
  face = new Float64Array(face);
  exchange = new Float64Array(exchange);
  if (face.length !== size || exchange.length !== cells) {
    throw new RangeError('Expected a face per address and an exchange per cell');
  }
  for (let i = 0; i < size; i++) {
    const boundary = stride === 1 ? (i + 1) % NX === 0 : i % cells + stride >= cells;
    const left = i < stride ? 0 : Math.max(0, -face[i - stride]);
    if (
      !(Math.abs(face[i]) <= 1 && retained(left, Math.max(0, face[i])) >= 0) ||
      (boundary && face[i] !== 0)
    ) {
      throw new RangeError('Invalid horizontal transfer at address ' + i);
    }
  }
  if (!exchange.every((e) => Math.abs(e) <= 0.5)) {
    throw new RangeError('Invalid equalization');
  }
  return { stride, face, exchange };
}

export function checkedExits({ exits, face, stride, exchange }, refills) {
  if (
    !Array.isArray(exits) || !exits.length ||
    face !== undefined || stride !== undefined || exchange !== undefined
  ) {
    throw new TypeError('Expected one discharge record');
  }
  const selectedCells = new Map(), seen = new Set();
  for (const { cell, depth, lost, selected } of exits) {
    const half = depth * (DX * DX) / 2;
    const rim = cell < NX || cell >= cells - NX || cell % NX === 0 || (cell + 1) % NX === 0;
    if (
      !Number.isInteger(cell) || cell < 0 || cell >= cells || !rim || seen.has(cell) ||
      !Number.isFinite(depth) || !Number.isFinite(lost) || !Number.isFinite(selected) ||
      !(0 < lost && lost <= half && 0 <= selected && selected <= lost)
    ) {
      throw new RangeError('Invalid or repeated outlet at cell ' + cell);
    }
    seen.add(cell);
    refills?.set(cell, { loss: lost / half, selected: selected / half });
    if (selected > 0) {
      selectedCells.set(cell, selected / half);
    }
  }
  return selectedCells;
}

export function initial(selectedCells, degree) {
  const fields = Array.from({ length: degree + 1 }, () => new Float64Array(size));
  for (const [i, weight] of selectedCells) {
    fields[0][i] = weight;
  }
  return fields;
}

// Read the coefficient one order below only when switching halves.
function equalize(i, exchange, same, below) {
  const upper = i < cells;
  const fraction = upper ? Math.max(0, exchange[i]) : Math.max(0, -exchange[i - cells]);
  const other = upper ? i + cells : i - cells;
  return (1 - fraction) * same[i] + fraction * (below ? below[other] : 0);
}

function horizontal(i, face, stride, temp) {
  const left = i < stride ? 0 : Math.max(0, -face[i - stride]);
  const right = Math.max(0, face[i]);
  let value = retained(left, right) * temp[i];
  if (left) {
    value += left * temp[i - stride];
  }
  if (right) {
    value += right * temp[i + stride];
  }
  return value;
}

function dense(steps, selectedCells) {
  const fields = initial(selectedCells, steps.length), temp = new Float64Array(size);
  for (const [step, { face, stride, exchange }] of steps.entries()) {
    // Descend so order j-1 still holds its value before this sweep.
    for (let j = step + 1; j >= 0; j--) {
      const same = fields[j], below = fields[j - 1];
      for (let i = 0; i < size; i++) {
        temp[i] = equalize(i, exchange, same, below);
      }
      for (let i = 0; i < size; i++) {
        same[i] = horizontal(i, face, stride, temp);
      }
    }
  }
  return fields;
}

// Follow incoming edges, first in the equalization, then in the sweep.
// In the scalar calculation a fully spent donor can still leave a
// subtraction residual in source.js. Keep that dependency too.
function predecessors(active, { face, stride, exchange }, scalar) {
  const middle = new Set(active);
  for (const i of active) {
    if (i < cells && exchange[i] < 0) {
      middle.add(i + cells);
    } else if (i >= cells && exchange[i - cells] > 0) {
      middle.add(i - cells);
    }
  }
  const donors = new Set();
  for (const i of middle) {
    const before = i < stride ? 0 : face[i - stride];
    if (scalar || retained(Math.max(0, -before), Math.max(0, face[i])) > 0) {
      donors.add(i);
    }
    if (before > 0) {
      donors.add(i - stride);
    }
    if (face[i] < 0) {
      donors.add(i + stride);
    }
  }
  return { middle, donors };
}

// Match source.reverse one donor at a time. The smaller face index
// contributes first, and both faces read the same provisional field.
function scalarEqualize(i, exchange, weights) {
  if (i < cells) {
    return weights[i] + Math.max(0, exchange[i]) * (weights[i + cells] - weights[i]);
  }
  return weights[i] + Math.min(0, exchange[i - cells]) * (weights[i] - weights[i - cells]);
}

function scalarHorizontal(i, face, stride, temp) {
  let value = temp[i];
  if (i >= stride && face[i - stride] < 0) {
    value += face[i - stride] * (temp[i] - temp[i - stride]);
  }
  if (face[i] > 0) {
    value += face[i] * (temp[i + stride] - temp[i]);
  }
  return value;
}

function sparse(steps, selectedCells, scalar) {
  const fields = initial(selectedCells, scalar ? 0 : steps.length), temp = new Float64Array(size);
  let active = new Set(selectedCells.keys());
  for (const [step, transfer] of steps.entries()) {
    if (scalar && transfer.refills) {
      // Both halves see the old upper weight. Preserve the sign of a
      // supplied zero selection as in source.reverse. At full loss a
      // negative rounding residue in top makes (1 - loss) * top be -0.
      const weights = fields[0];
      for (const [i, { loss, selected }] of transfer.refills) {
        const top = weights[i], bottom = weights[i + cells];
        weights[i + cells] = bottom + 0.5 * loss * (top - bottom);
        weights[i] = selected + (1 - loss) * top;
        if (active.has(i)) {
          active.add(i + cells);
        }
      }
      continue;
    }
    const { face, stride, exchange } = transfer;
    const { middle, donors } = predecessors(active, transfer, scalar);
    for (let j = scalar ? 0 : step + 1; j >= 0; j--) {
      const same = fields[j], below = fields[j - 1];
      for (const i of middle) {
        temp[i] = scalar ? scalarEqualize(i, exchange, same) : equalize(i, exchange, same, below);
      }
      for (const i of active) {
        same[i] = 0;
      }
      for (const i of donors) {
        same[i] = scalar ? scalarHorizontal(i, face, stride, temp) : horizontal(i, face, stride, temp);
      }
      for (const i of middle) {
        temp[i] = 0;
      }
    }
    active = donors;
  }
  return scalar ? fields[0] : fields;
}

export function scalarResponse(steps, selectedCells) {
  return sparse(steps, selectedCells, true);
}

// Each address enters the frontier once. File it under each newly
// reachable order as edges arrive, so the arithmetic can run in descending
// order with just one temporary field. A zero weight never removes a bit.
export class Frontier {
  constructor(orders, packed = false) {
    this.packed = packed;
    this.masks = new Uint32Array(size);
    this.addresses = new Uint32Array(size);
    this.count = 0;
    this.rows = Array.from({ length: orders }, () => new Uint32Array(16));
    this.lengths = new Uint32Array(orders);
  }
  add(i, mask) {
    const old = this.masks[i];
    if (!old) {
      this.addresses[this.count++] = i;
    }
    this.masks[i] = old | mask;
    for (let bits = mask & ~old; bits; bits &= bits - 1) {
      const bit = 31 - Math.clz32(bits & -bits);
      const j = this.packed ? 2 * bit + (i < cells ? 0 : 1) : bit;
      const at = this.lengths[j]++;
      if (at === this.rows[j].length) {
        const row = new Uint32Array(2 * at);
        row.set(this.rows[j]);
        this.rows[j] = row;
      }
      this.rows[j][at] = i;
    }
  }
  clear() {
    for (let k = 0; k < this.count; k++) {
      this.masks[this.addresses[k]] = 0;
    }
    this.count = 0;
    this.lengths.fill(0);
  }
}

export function predecessorsByOrder(active, middle, { face, stride, exchange }) {
  for (let k = 0; k < active.count; k++) {
    const i = active.addresses[k], mask = active.masks[i];
    middle.add(i, mask);
    if (i < cells && exchange[i] < 0) {
      // With packed parity the bit for 2k upstairs already names
      // order 2k+1 downstairs. Coming back shifts to bit k+1.
      middle.add(i + cells, active.packed ? mask : mask << 1);
    } else if (i >= cells && exchange[i - cells] > 0) {
      middle.add(i - cells, mask << 1);
    }
  }
  active.clear();
  for (let k = 0; k < middle.count; k++) {
    const i = middle.addresses[k], mask = middle.masks[i];
    const before = i < stride ? 0 : face[i - stride];
    if (retained(Math.max(0, -before), Math.max(0, face[i])) > 0) {
      active.add(i, mask);
    }
    if (before > 0) {
      active.add(i - stride, mask);
    }
    if (face[i] < 0) {
      active.add(i + stride, mask);
    }
  }
}

export function evaluateOrders(active, middle, fields, temp, highest, { face, stride, exchange }) {
  let vertical = 0, horizontalVisits = 0;
  for (let j = highest; j >= 0; j--) {
    const same = fields[j], below = fields[j - 1];
    const via = middle.rows[j], donors = active.rows[j];
    const n = middle.lengths[j], m = active.lengths[j];
    vertical += n;
    horizontalVisits += m;
    // The middle includes every old bit. Only this address reads
    // same[i], and lower orders have yet to change.
    for (let k = 0; k < n; k++) {
      const i = via[k];
      temp[i] = equalize(i, exchange, same, below);
      same[i] = 0;
    }
    for (let k = 0; k < m; k++) {
      const i = donors[k];
      same[i] = horizontal(i, face, stride, temp);
    }
    for (let k = 0; k < n; k++) {
      temp[via[k]] = 0;
    }
  }
  return { vertical, horizontal: horizontalVisits };
}

// The optional report gives final masks, coefficient visits and retained
// scratch array bytes, excluding the outputs and copied history.
function masked(steps, selectedCells, report) {
  const fields = initial(selectedCells, steps.length), temp = new Float64Array(size);
  const active = new Frontier(fields.length), middle = new Frontier(fields.length);
  for (const i of selectedCells.keys()) {
    active.add(i, 1);
  }
  let vertical = 0, horizontalVisits = 0;
  for (const [step, transfer] of steps.entries()) {
    predecessorsByOrder(active, middle, transfer);
    const counts = evaluateOrders(active, middle, fields, temp, step + 1, transfer);
    vertical += counts.vertical;
    horizontalVisits += counts.horizontal;
    middle.clear();
  }
  if (report) {
    const bytes = (f) => [f.addresses, f.masks, f.lengths, ...f.rows].reduce((n, a) => n + a.byteLength, 0);
    report({
      masks: active.masks,
      vertical,
      horizontal: horizontalVisits,
      scratchBytes: temp.byteLength + bytes(active) + bytes(middle),
    });
  }
  return fields;
}

// Independent full-grid reachability. Bit j means a positive path with
// j switches, even if the product of its fractions underflows.
function support(steps, selectedCells) {
  const bits = new Uint32Array(size), temp = new Uint32Array(size);
  for (const i of selectedCells.keys()) {
    bits[i] = 1;
  }
  for (const { face, stride, exchange } of steps) {
    for (let i = 0; i < cells; i++) {
      const top = bits[i], bottom = bits[i + cells];
      temp[i] = top | (exchange[i] > 0 ? bottom << 1 : 0);
      temp[i + cells] = bottom | (exchange[i] < 0 ? top << 1 : 0);
    }
    for (let i = 0; i < size; i++) {
      const a = i < stride ? 0 : Math.max(0, -face[i - stride]);
      const b = Math.max(0, face[i]);
      const stays = a >= 0.5 ? b < 1 - a : a < 1 - b;
      bits[i] = stays ? temp[i] : 0;
    }
    for (let i = 0; i < size; i++) {
      if (face[i] > 0) {
        bits[i] |= temp[i + stride];
      } else if (face[i] < 0) {
        bits[i + stride] |= temp[i];
      }
    }
  }
  return bits;
}

// Validate and copy one history outside the timed calls. Each series
// returns fields[order][address]. Upper addresses precede lower ones.
export function prepareSeries(transfers) {
  if (!Array.isArray(transfers) || transfers.length < 1 || transfers.length > 17) {
    throw new RangeError('Expected up to 16 sweeps and one final spill');
  }
  const selectedCells = checkedExits(transfers.at(-1));
  const steps = Array.from(transfers.slice(0, -1), checkedSweep).reverse();
  function read(cells) {
    return {
      dense: () => dense(steps, cells),
      sparse: () => sparse(steps, cells, false),
      masked: (report) => masked(steps, cells, report),
      reverse: () => sparse(steps, cells, true),
      support: () => support(steps, cells),
    };
  }
  return {
    ...read(selectedCells),
    // Restrict the terminal observation on this same release. At a
    // corner the captured cell can include two selected sends.
    atCell(i) {
      if (!selectedCells.has(i)) {
        throw new RangeError('Expected a selected outlet cell');
      }
      return read(new Map([[i, selectedCells.get(i)]]));
    },
  };
}
