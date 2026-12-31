// Rotate a horizontal straining flow underneath a fixed disk. Compare
// prescribed transfers with the water obtained by releasing that flow.
import { DT, DX, NX, NY, Pool } from '../site/freeboard/fluid.js';
import { L, W } from '../site/freeboard/dimensions.js';
import { CornerPool, FittedPool, JointPool, JointSlabs } from './joint.js';
import { jointTransport } from './joint_dye.js';
import { transport } from './dye.js';
import { reconstruct } from './reconstruct.js';
import { doseAt } from './dose.js';
import { follow, inventory } from './experiment.js';

const cells = NX * NY;
const field = () => new Float64Array(cells);
const disk = { x: L / 2, y: W / 2, layer: 'upper', radius: 0.06, tick: 0, mg: 1 };

// In the core, upper velocity (x,-y) in local metres with strain
// 1/s, rotated through the chosen angle. The lower flow is the reverse.
// Use a radial cutoff so the stream function vanishes at every wall.
// Difference its vertex values along faces. Each layer's divergence
// vanishes even in the taper, before the two directions are split.
function current(degrees, dt) {
  const angle = degrees * Math.PI / 90;
  function stream(i, j) {
    const x = (i - NX / 2) * DX, y = (j - NY / 2) * DX;
    const r = Math.hypot(x, y);
    const window = r < 0.75 ? 1 : r > 1.95 ? 0 : Math.cos((r - 0.75) * Math.PI / 2.4) ** 2;
    return window * (Math.cos(angle) * x * y + Math.sin(angle) * (y * y - x * x) / 2);
  }
  const h = field().fill(1), excess = field();
  function axis(alongX) {
    return { alongX, dt, h, depth: h, mass: field(), contrast: field(), excess: field() };
  }
  const x = axis(true), y = axis(false);
  for (let k = 0; k < cells; k++) {
    const i = k % NX, j = Math.floor(k / NX), corner = stream(i + 1, j + 1);
    x.contrast[k] = (corner - stream(i + 1, j)) / DX;
    y.contrast[k] = (stream(i, j + 1) - corner) / DX;
    x.excess[k] = dt / DX * ((i ? x.contrast[k - 1] : 0) - x.contrast[k]);
    y.excess[k] = dt / DX * ((j ? y.contrast[k - NX] : 0) - y.contrast[k]);
    excess[k] = x.excess[k] + y.excess[k];
    if (!(Math.abs(excess[k]) < 1e-12)) {
      throw new Error('Prescribed layer divergence at cell ' + k);
    }
  }
  return { x, y, h, depth: h, excess, dt };
}
function release(pool, { x, y, h }) {
  pool.h.set(h);
  for (let k = 0; k < cells; k++) {
    pool.sx[k] = (x.contrast[k] + (k % NX ? x.contrast[k - 1] : 0)) / 2;
    pool.sy[k] = (y.contrast[k] + (k >= NX ? y.contrast[k - NX] : 0)) / 2;
  }
}

// Volume-weighted rms relative velocity in a central 35 cm radius.
function relative(pool) {
  let volume = 0, square = 0;
  for (let k = 0; k < cells; k++) {
    const x = (k % NX + 0.5) * DX - disk.x, y = (Math.floor(k / NX) + 0.5) * DX - disk.y;
    if (x * x + y * y < 0.35 ** 2) {
      volume += pool.h[k];
      square += 4 * (pool.sx[k] ** 2 + pool.sy[k] ** 2) / pool.h[k];
    }
  }
  return Math.sqrt(square / volume);
}

// Project the first change of the two momenta onto -r, before mixing.
// At release the mean vanishes and the shear is a traceless strain.
// Its projection sums to zero over this symmetric set. Initial h = 1 m.
function acceleration(pool, dt) {
  let mean = 0, contrast = 0, weight = 0;
  for (let k = 0; k < cells; k++) {
    const x = (k % NX + 0.5 - NX / 2) * DX, y = (Math.floor(k / NX) + 0.5 - NY / 2) * DX;
    if (x * x + y * y < 0.35 ** 2) {
      weight += x * x + y * y;
      mean -= x * pool.mx[k] + y * pool.my[k];
      contrast -= x * pool.sx[k] + y * pool.sy[k];
    }
  }
  return { mean: mean / (dt * weight), contrast: contrast / (dt * weight) };
}

// The prescribed control uses the measured face volumes with no
// momentum evolution. Only this control has exact zero dye below.
// In the released run even the initially level surface can change.
export function rotation(
  degrees,
  { Water = Pool, method = 'donor', hz = 120 * (NX / 192), prescribed = false } = {},
) {
  if (
    !Number.isFinite(degrees) || !Number.isInteger(hz / 4) || hz < 1 / DT ||
    ![Pool, JointPool, JointSlabs, FittedPool, CornerPool].includes(Water) ||
    !['donor', 'linear'].includes(method)
  ) {
    throw new RangeError('Choose an angle, water, tracer and clock with an integral quarter second');
  }
  const flow = current(degrees, 1 / hz);
  const dye = new Float64Array(2 * cells);
  doseAt(disk, hz)(dye, 0);
  if (prescribed) {
    const scratch = new Float64Array(dye.length);
    const step = method === 'linear' ? reconstruct : transport;
    for (let t = 0; t < hz / 4; t++) {
      if (Water !== Pool) {
        jointTransport(dye, flow, scratch, method === 'linear');
      } else {
        const first = t % 2 ? flow.x : flow.y, second = t % 2 ? flow.y : flow.x;
        step(dye, first, scratch);
        step(dye, second, scratch);
      }
    }
    const sum = (a, b) => a + b;
    if (!(Math.abs(dye.reduce(sum, 0) - disk.mg) < 1e-11)) {
      throw new Error('Dye missing in prescribed flow');
    }
    return { lower: dye.subarray(cells).reduce(sum, 0) };
  }
  const pool = new Water(Infinity, 1 / hz);
  release(pool, flow);
  const before = relative(pool);
  const { observer, balance } = follow(pool, dye, method);
  let steps = 0, inward;
  observer.afterTransport = (p, dt) => {
    inward ??= acceleration(p, dt);
  };
  observer.afterMix = () => {
    steps++;
  };
  while (pool.tick < hz / 4) {
    pool.step(observer);
  }
  return { ...inventory(dye, balance, disk.mg, disk.layer), before, after: relative(pool), steps, inward };
}
