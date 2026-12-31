// Reuse a passive history. Select all the final sends or the sends at
// one final cell. Earlier discharges always remove water and refill.
import { NX, NY } from '../../site/freeboard/fluid.js';
import { prepare, run } from '../pool.js';
import { captureExits, captureSweep } from '../source.js';
import {
  checkedExits,
  checkedSweep,
  evaluateOrders,
  Frontier,
  initial,
  predecessorsByOrder,
  scalarResponse,
} from './series.js';

const cells = NX * NY;
const maxDegree = 63;

// Capture from tick 72. The last discharge is at the requested deadline.
// The public history can also be given directly to source.reverse.
export function captureHistory(end = 78) {
  if (!Number.isSafeInteger(end) || end < 78 || 2 * (end - 72) > maxDegree) {
    throw new RangeError('Expected a spill date within the 63-stage limit');
  }
  const { water, reached } = prepare();
  if (!reached || water.tick !== 72) {
    throw new Error('Missing tick 72 release');
  }
  const records = [];
  const trial = run(water, {
    end,
    crest: 1.46,
    afterSweep(s) {
      if (records.length >= maxDegree) {
        throw new RangeError('More than 63 sweeps and prior discharges');
      }
      records.push(captureSweep(s));
    },
    afterExits(sends, time) {
      if (sends.length) {
        records.push(captureExits(sends, time, () => time === end / water.hz));
      }
    },
  });
  if (!trial.reached || !records.at(-1)?.exits?.some((e) => e.selected > 0)) {
    throw new Error('No final spill at the deadline');
  }
  return records;
}

// Bit k denotes order 2k at an upper address and 2k+1 at a lower
// address. In reverse, a refill moves an upper bit to the same bit
// of the lower mask, adding one to its actual order.
function refill(active, before, fields, refills) {
  for (let k = 0; k < active.count; k++) {
    const i = active.addresses[k], mask = active.masks[i];
    const send = refills.get(i);
    if (!send || send.loss < 1) {
      before.add(i, mask);
    }
    // A recorded positive send counts even if its ratio underflows.
    if (send) {
      before.add(i + cells, mask);
    }
  }
  if (fields) {
    for (const [i, { loss }] of refills) {
      const lower = i + cells;
      const fraction = 0.5 * loss;
      for (let bits = active.masks[i] | active.masks[lower]; bits; bits &= bits - 1) {
        const j = 2 * (31 - Math.clz32(bits & -bits));
        const top = fields[j][i], bottom = fields[j + 1][lower];
        fields[j + 1][lower] = (1 - fraction) * bottom + fraction * top;
        fields[j][i] = (1 - loss) * top;
      }
    }
  }
}

// Keep a path even if its coefficient rounds to zero. Expose plain
// order bits so callers never need to know the parity encoding.
function byOrder(steps, selection, weights) {
  const orders = steps.length + 1;
  const fields = weights ? initial(selection, steps.length) : null;
  const temp = weights ? new Float64Array(2 * cells) : null;
  let active = new Frontier(orders, true), middle = new Frontier(orders, true);
  for (const cell of selection.keys()) {
    active.add(cell, 1);
  }
  for (const [step, transfer] of steps.entries()) {
    if (transfer.refills) {
      refill(active, middle, fields, transfer.refills);
      [active, middle] = [middle, active];
    } else {
      predecessorsByOrder(active, middle, transfer);
      if (fields) {
        evaluateOrders(active, middle, fields, temp, step + 1, transfer);
      }
    }
    middle.clear();
  }
  if (fields) {
    return fields;
  }
  const masks = new BigUint64Array(2 * cells);
  for (let j = 0; j < orders; j++) {
    const bit = 1n << BigInt(j);
    for (let k = 0; k < active.lengths[j]; k++) {
      masks[active.rows[j][k]] |= bit;
    }
  }
  return masks;
}

function reader(records, owned) {
  const length = Array.isArray(records) ? records.length : 0;
  if (!Number.isSafeInteger(length) || length < 1 || length > maxDegree + 1) {
    throw new RangeError('Expected up to 63 stages and a final discharge');
  }
  const last = length - 1;
  const selected = checkedExits(records[last]);
  const steps = [];
  let sweeps = 0;
  for (let k = last - 1; k >= 0; k--) {
    const record = records[k];
    if (record.exits !== undefined) {
      const refills = new Map();
      if (checkedExits(record, refills).size) {
        throw new RangeError('Only the final discharge may be selected');
      }
      steps.push({ refills });
    } else {
      steps.push(owned ? record : checkedSweep(record));
      sweeps++;
    }
  }
  function select(cell) {
    if (cell === undefined) {
      return selected;
    }
    if (!selected.has(cell)) {
      throw new RangeError('Expected a selected outlet cell');
    }
    return new Map([[cell, selected.get(cell)]]);
  }
  return Object.freeze({
    sweeps,
    discharges: steps.length + 1 - sweeps,
    degree: steps.length,
    outlets: Object.freeze([...selected.keys()]),
    reverse: (cell) => scalarResponse(steps, select(cell)),
    masked: (cell) => byOrder(steps, select(cell), true),
    support: (cell) => byOrder(steps, select(cell), false),
  });
}

// A supplied history always gets checked and copied. Only the capture
// below owns the fresh arrays produced by captureSweep from the outset.
export function prepareReader(records) {
  return reader(records, false);
}

export function captureReader(end = 78) {
  return reader(captureHistory(end), true);
}
