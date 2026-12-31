// Integrate a uniform disk over the cells it meets. Split rectangles at
// the axes through the centre, then work in one quadrant of a unit disk.
import { DX, NX, NY } from '../site/freeboard/fluid.js';

const arc = (x) => Math.sqrt((1 - x) * (1 + x));

// A drop grazing the rim can leave a very thin circular segment.
// Subtracting two nearby antiderivatives would lose that entire dose.
function segment(chord) {
  const angle = 2 * Math.asin(chord / 2);
  if (angle < 0.01) {
    const q = angle ** 2;
    return angle * q / 12 * (1 - q / 20 + q * q / 840);
  }
  return (angle - Math.sin(angle)) / 2;
}

function quadrant([left, right], [low, high]) {
  const bottom = arc(low), top = arc(high);
  const end = Math.min(right, bottom);
  if (end <= left) {
    return 0;
  }
  if (end <= top) {
    return (end - left) * (high - low);
  }
  // Full rectangle, trapezoid under the chord, then the circular segment.
  const bend = Math.max(left, top);
  const a = bend === top ? high : arc(bend);
  const b = end === bottom ? low : arc(end);
  const width = end - bend;
  return (bend - left) * (high - low) + width * ((a - low) + (b - low)) / 2 +
    segment(Math.hypot(width, a - b));
}

function pieces(start, stop) {
  const a = Math.max(-1, start), b = Math.min(1, stop);
  if (a >= b) {
    return [];
  }
  if (a >= 0) {
    return [[a, b]];
  }
  return b > 0 ? [[0, -a], [0, b]] : [[-b, -a]];
}

// Coordinates in metres, layer zero in the mass array is upper.
// A portion of a drop outside the pool stays in the bottle.
export function footprint({ x, y, radius, layer }) {
  if (
    ![x, y, radius].every(Number.isFinite) || radius <= 0 ||
    (layer !== 'upper' && layer !== 'lower')
  ) {
    throw new RangeError('Specify a disk in metres and an upper or lower layer');
  }
  const offset = layer === 'upper' ? 0 : NX * NY;
  const cells = [];
  const firstX = Math.max(0, Math.floor((x - radius) / DX));
  const firstY = Math.max(0, Math.floor((y - radius) / DX));
  const endX = Math.min(NX, Math.ceil((x + radius) / DX));
  const endY = Math.min(NY, Math.ceil((y + radius) / DX));
  let total = 0;
  for (let j = firstY; j < endY; j++) {
    const rows = pieces((j * DX - y) / radius, ((j + 1) * DX - y) / radius);
    for (let i = firstX; i < endX; i++) {
      const cols = pieces((i * DX - x) / radius, ((i + 1) * DX - x) / radius);
      let area = 0;
      for (const row of rows) {
        for (const col of cols) {
          area += quadrant(col, row);
        }
      }
      if (area > 0) {
        cells.push({ index: offset + j * NX + i, fraction: area / Math.PI });
        total += area / Math.PI;
      }
    }
  }
  const inside = x >= radius && y >= radius && x + radius <= NX * DX && y + radius <= NY * DX;
  if (total > 1 + 1e-11 || (inside && Math.abs(1 - total) > 1e-11)) {
    throw new RangeError('Cannot resolve disk coverage');
  }
  if (inside || total > 1) {
    for (const cell of cells) {
      cell.fraction /= total;
    }
    total = 1;
  }
  return { cells, fraction: total };
}

export function doseAt(dose, hz) {
  const { cells, fraction } = footprint(dose);
  const { tick, mg, from, until, rate } = dose;
  const drop = tick !== undefined;
  if (drop) {
    if (
      !Number.isSafeInteger(tick) || tick < 0 || !Number.isFinite(mg) || mg < 0 ||
      [from, until, rate].some((x) => x !== undefined)
    ) {
      throw new RangeError('A drop needs one tick and a mass in mg');
    }
  } else if (
    ![from, until, rate].every(Number.isFinite) || from < 0 || until <= from ||
    rate < 0 || mg !== undefined
  ) {
    throw new RangeError('A pour needs a time interval in seconds and a rate in mg/s');
  }
  return (dye, at) => {
    const amount = drop
      ? (tick === at ? mg : 0)
      : rate * Math.max(0, Math.min(until, (at + 1) / hz) - Math.max(from, at / hz));
    if (amount > 0) {
      for (const { index, fraction } of cells) {
        dye[index] += amount * fraction;
      }
    }
    return { offered: amount, delivered: amount * fraction };
  };
}
