// A passive experiment on either water update. Keep the dye and the
// independent path samples outside the pool, using its accepted clock.
import { DT, DX, firstLane, NX, NY, Pool, rimCell } from '../site/freeboard/fluid.js';
import { makeHoop } from '../site/freeboard/hoop.js';
import { JointPool } from './joint.js';
import { jointTransport } from './joint_dye.js';
import { discharge, transport } from './dye.js';
import { reconstruct } from './reconstruct.js';
import { doseAt } from './dose.js';
import { observeSweeps } from './transfers.js';

const cells = NX * NY;
const sum = (a, b) => a + b;

// Supply the observer only from the instant of marking. Keep both gross
// directions in mg. A zero signed transfer can hide a round trip.
export function follow(pool, dye, method = 'donor', witness) {
  if (pool.out || !['donor', 'linear'].includes(method)) {
    throw new RangeError('Use a fresh outlet and choose donor or linear transport');
  }
  const linear = method === 'linear';
  const scratch = new Float64Array(2 * cells), sends = [];
  const balance = { down: 0, up: 0, refill: 0, escaped: 0 };
  const joint = pool instanceof JointPool;
  const advance = linear ? reconstruct : transport;
  function move(s) {
    if (joint) {
      jointTransport(dye, s, scratch, linear);
    } else {
      advance(dye, s, scratch);
    }
    // The donor now has depth H/2 and the same concentration as
    // the |e|/2 it just sent vertically.
    for (let k = 0; k < cells; k++) {
      const e = s.excess[k];
      if (e > 0) {
        balance.down += dye[k] * (e / s.depth[k]);
      } else if (e < 0) {
        balance.up += dye[k + cells] * (-e / s.depth[k]);
      }
    }
  }
  pool.out = (side, lane, volume) => {
    const cell = rimCell(side, lane);
    sends.push({ face: firstLane(side) + lane, cell, volume, depth: pool.h[cell] });
  };
  function afterSpill(p, dt) {
    if (sends.length) {
      for (const { cell, volume, depth } of sends) {
        balance.refill += dye[cell + cells] * (volume / (depth * DX * DX));
      }
      const { recovered } = discharge(dye, sends);
      for (const mg of recovered) {
        balance.escaped += mg;
      }
      sends.length = 0;
    }
    witness?.afterSpill(p, dt);
  }
  const observer = joint ? { joint: move, afterSpill } : { ...observeSweeps(move), afterSpill };
  return { observer, balance };
}

export function inventory(dye, balance, delivered, layer) {
  const upper = dye.subarray(0, cells).reduce(sum, 0);
  const lower = dye.subarray(cells).reduce(sum, 0);
  const { escaped, up, down, refill } = balance;
  const expected = (layer === 'lower' ? delivered : 0) + down - up - refill;
  const tol = 1e-10 * delivered;
  if (!(Math.abs(upper + lower + escaped - delivered) <= tol && Math.abs(expected - lower) <= tol)) {
    throw new Error('The dose and vertical transfers do not balance');
  }
  return { upper, lower, ...balance };
}

// Impulse's original path. In the edited run, skip the first interval
// of the second stroke and rejoin on schedule. The motor and hand
// respond to the water in that run. Detaching the hoop removes its
// contact from tick 84 onwards. A null disk runs the clear control.
export function moving({
  Water = Pool,
  method = 'donor',
  disk = {},
  end = 180,
  witness,
  skip = false,
  detach = false,
} = {}) {
  if (typeof skip !== 'boolean' || typeof detach !== 'boolean') {
    throw new RangeError('Choose whether to skip one hand push and whether to detach the hoop');
  }
  const drop = {
    x: 166 * 10 / 192,
    y: 20.5 * 10 / 192,
    radius: 0.06,
    layer: 'upper',
    mg: 1,
    tick: 84,
    ...disk,
  };
  if (
    !Number.isSafeInteger(end) || end < 0 ||
    (disk !== null && (!Number.isSafeInteger(drop.tick) || drop.tick > end || typeof disk !== 'object')) ||
    (disk === null && witness)
  ) {
    throw new RangeError('Check the marked tick and end tick');
  }
  const pool = new Water(), hoop = makeHoop({ x: 7.9, y: 2.9, inertia: 1.6 });
  const { hand } = pool;
  hand.feed(0, 6.8, 1.8, true);
  hand.feed(0.45, 9.5, 4.5);
  const t = skip ? 84 * DT + DT : 0.7, f = (t - 0.7) / (0.95 - 0.7);
  hand.feed(t, 9.5 + (8.1 - 9.5) * f, 4.5 + (4.7 - 4.5) * f, true);
  hand.feed(0.95, 8.1, 4.7);
  const checks = [];
  function step(observer) {
    if (!detach && pool.tick === 90) {
      hoop.free();
    }
    if (pool.tick >= 60 && (!detach || pool.tick < 84)) {
      hoop.couple(pool);
    }
    pool.step(observer);
  }
  const start = disk ? drop.tick : end;
  const apply = disk ? doseAt(drop, 1 / DT) : null;
  while (pool.tick < start) {
    step();
  }
  if (!apply) {
    return { pool, hoop: hoop.read(), checks };
  }
  const dye = new Float64Array(2 * cells);
  const { delivered } = apply(dye, start);
  const { observer, balance } = follow(pool, dye, method, witness);
  for (;;) {
    const tick = pool.tick;
    if (tick === start || tick === 114 || tick === end) {
      const totals = inventory(dye, balance, delivered, drop.layer);
      checks.push({ tick, totals, ...witness?.read(dye, balance.escaped) });
    }
    if (tick === end) {
      pool.out = null;
      return { pool, hoop: hoop.read(), dye, checks, ...balance };
    }
    step(observer);
  }
}
