import { DX, NX, NY } from '../site/freeboard/fluid.js';

const cells = NX * NY;

function record() {
  return {
    alongX: false,
    dt: 0,
    h: new Float64Array(cells),
    depth: new Float64Array(cells),
    mass: new Float64Array(cells),
    contrast: new Float64Array(cells),
    excess: new Float64Array(cells),
  };
}

// Spread this observer into Pool.step. Read each sweep synchronously.
// The same scratch space serves every accepted pair and every retry.
// At k, h and depth bracket the sweep. mass and contrast cross the
// positive face of k, and excess is the imbalance before exchange.
export function observeSweeps(callback) {
  if (typeof callback !== 'function') {
    throw new TypeError('Expected a sweep callback');
  }
  const first = record(), second = record();
  return {
    sweeps: {
      first,
      second,
      accepted(alongX, dt) {
        first.alongX = alongX;
        second.alongX = !alongX;
        first.dt = second.dt = dt;
        callback(first);
        callback(second);
      },
    },
  };
}

// line is the first column (x) or row (y) on the positive side.
// [start, end) selects lanes along the curtain.
export function checkCurtain({ axis, line, start = 0, end = axis === 'x' ? NY : NX }) {
  const x = axis === 'x';
  if (
    (!x && axis !== 'y') || !Number.isInteger(line) || line <= 0 || line >= (x ? NX : NY) ||
    !Number.isInteger(start) || !Number.isInteger(end) || start < 0 || start >= end || end > (x ? NY : NX)
  ) {
    throw new RangeError('Choose an interior x or y face and a nonempty range of lanes');
  }
  return { axis, line, start, end };
}

// Both directions are positive amounts in litres, with optional dye masses in milligrams.
export function curtain(s, position, dye) {
  const { axis, line, start, end } = checkCurtain(position);
  const x = axis === 'x';
  if (x !== s.alongX) {
    return;
  }
  if (dye !== undefined && (!(dye instanceof Float64Array) || dye.length !== 2 * cells)) {
    throw new RangeError('Expected the upper and lower dye masses before this sweep');
  }

  const stride = x ? 1 : NX;
  const ratio = s.dt / DX, litres = DX * DX * 500;
  const totals = () => dye ? { plus: 0, minus: 0, dyePlus: 0, dyeMinus: 0 } : { plus: 0, minus: 0 };
  const upper = totals(), lower = totals();
  function add(layer, offset, k, rate) {
    if (rate === 0) {
      return;
    }
    // Use the same doubled layer depth and donor share as transport.
    const moved = ratio * Math.abs(rate);
    layer[rate > 0 ? 'plus' : 'minus'] += moved * litres;
    if (dye) {
      const donor = rate > 0 ? k : k + stride;
      const mass = dye[offset + donor] * (moved / s.h[donor]);
      if (!Number.isFinite(mass) || mass < 0) {
        throw new RangeError('Invalid dye transfer');
      }
      layer[rate > 0 ? 'dyePlus' : 'dyeMinus'] += mass;
    }
  }
  let counterflow = false;
  for (let lane = start; lane < end; lane++) {
    const k = (line - 1) * stride + lane * (x ? NX : 1);
    const up = s.mass[k] + s.contrast[k], down = s.mass[k] - s.contrast[k];
    if ((up > 0 && down < 0) || (up < 0 && down > 0)) {
      counterflow = true;
    }
    add(upper, 0, k, up);
    add(lower, cells, k, down);
  }
  return { upper, lower, counterflow };
}
