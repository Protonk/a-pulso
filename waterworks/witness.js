// Follow the same launch in three ways. Only the bottle carries mass.
// The two sets of points share Traces' stencil, dates and wall test.
import { L, W } from '../site/freeboard/dimensions.js';
import { DX, mixingAt, NX, NY } from '../site/freeboard/fluid.js';
import { Traces } from '../site/freeboard/traces.js';
import { clock, crossWeight, fastMean, meanStep, middle, shearStep, slowMean } from '../site/motion.js';

const cells = NX * NY;

// Integrate the upper half's velocity over the same viscous clock as
// the surface reconstruction. Both moments evolve during this interval.
class Upper extends Traces {
  column(pool, k, dt) {
    if (this.sampled[k]) {
      return;
    }
    const t = clock(mixingAt(k), dt, pool.h[k]);
    const a = slowMean(t), b = fastMean(t), c = middle(a, b), d = crossWeight(a, b);
    const upper = (m, s) => meanStep(c, d, m, s) + shearStep(c, d, m, s);
    this.meanX[k] = upper(pool.mx[k], pool.sx[k]);
    this.meanY[k] = upper(pool.my[k], pool.sy[k]);
    this.sampled[k] = 1;
  }
}

// Centre offsets from the launch, rms radius and rms widths along the
// principal axes, in metres. A curved strand can contribute to both
// widths. Each point gets one vote. Each half-cell contributes its mg.
function moments({ x, y, cut }) {
  let total = 0, right = 0, sumX = 0, sumY = 0, xx = 0, xy = 0, yy = 0;
  function add(u, v, weight) {
    total += weight;
    if (u > cut) {
      right += weight;
    }
    const a = u - x, b = v - y;
    sumX += weight * a;
    sumY += weight * b;
    xx += weight * a * a;
    xy += weight * a * b;
    yy += weight * b * b;
  }
  function read() {
    if (!total) {
      return { right, dx: null, dy: null, rms: null, major: null, minor: null };
    }
    const dx = sumX / total, dy = sumY / total;
    const a = xx / total - dx * dx, b = yy / total - dy * dy, c = xy / total - dx * dy;
    const delta = Math.hypot(a - b, 2 * c);
    const rms = Math.sqrt(Math.max(0, a + b));
    const major = Math.sqrt(Math.max(0, (a + b + delta) / 2));
    const minor = Math.sqrt(Math.max(0, (a + b - delta) / 2));
    return { right, dx, dy, rms, major, minor };
  }
  return {
    add,
    read,
    get total() {
      return total;
    },
  };
}

function inventory(dye, escaped, launch) {
  if (
    !(dye instanceof Float64Array) || dye.length !== 2 * cells ||
    !Number.isFinite(escaped) || escaped < 0
  ) {
    throw new RangeError('Expected two half-column fields and escaped dye in mg');
  }
  const both = moments(launch);
  function layer(offset) {
    const half = moments(launch);
    for (let k = 0; k < cells; k++) {
      const mass = dye[offset + k];
      if (!Number.isFinite(mass) || mass < 0) {
        throw new RangeError('Expected nonnegative finite dye masses');
      }
      if (mass) {
        const x = (k % NX + 0.5) * DX, y = (Math.floor(k / NX) + 0.5) * DX;
        half.add(x, y, mass);
        both.add(x, y, mass);
      }
    }
    return { mass: half.total, ...half.read() };
  }
  const upper = layer(0), lower = layer(cells);
  return { mass: both.total, ...both.read(), upper, lower, escaped };
}

const inside = ({ x, y }) => x >= 0 && x <= L && y >= 0 && y <= W;

// Length sums chords between neighbouring samples. Count strict side
// changes, ignoring touches. Neither measure reconnects a broken curve.
function curve(points, closed, cut, counts) {
  if (counts.count !== points.length) {
    return { ...counts, length: null, crossings: null };
  }
  let length = 0, crossings = 0, first = 0, last = 0;
  let previous = closed ? points.at(-1) : points[0];
  for (const p of points) {
    length += Math.hypot(p.x - previous.x, p.y - previous.y);
    previous = p;
    const side = Math.sign(p.x - cut);
    if (side) {
      if (side * last < 0) {
        crossings++;
      }
      first ||= side;
      last = side;
    }
  }
  if (closed && last * first < 0) {
    crossings++;
  }
  return { ...counts, length, crossings };
}

function release(traces, launch) {
  const { x, y, radius, samples, side, cut, diameter } = launch;
  const line = [], rim = [], patch = [];
  for (let i = 0; i <= samples; i++) {
    const offset = radius * (2 * i / samples - 1);
    line.push(diameter === 'x' ? { x: x + offset, y } : { x, y: y + offset });
    if (i < samples) {
      const angle = 2 * Math.PI * i / samples;
      rim.push({ x: x + radius * Math.cos(angle), y: y + radius * Math.sin(angle) });
    }
  }
  for (let j = 0; j < side; j++) {
    for (let i = 0; i < side; i++) {
      const u = (2 * i + 1 - side) / side, v = (2 * j + 1 - side) / side;
      if (u * u + v * v < 1) {
        patch.push({ x: x + radius * u, y: y + radius * v });
      }
    }
  }
  // Keep original order independently of Traces' survivor list. A point
  // leaving the horizontal domain is lost even at a sealed wall. This
  // event says nothing about how much water went over the rim.
  traces.drifters = [...line, ...rim, ...patch].filter(inside);
  const outside = new Map([line, rim, patch].map((set) => [set, set.length - set.filter(inside).length]));
  function positions() {
    const live = new Set(traces.drifters);
    const copy = (p) => live.has(p) ? { x: p.x, y: p.y } : null;
    return { line: line.map(copy), rim: rim.map(copy), patch: patch.map(copy) };
  }
  function read() {
    const live = new Set(traces.drifters);
    function counts(points) {
      const count = points.filter((p) => live.has(p)).length;
      const clipped = outside.get(points);
      return { count, clipped, lost: points.length - clipped - count };
    }
    const cloud = moments(launch), raster = moments(launch);
    for (const point of patch) {
      if (live.has(point)) {
        cloud.add(point.x, point.y, 1);
        // Round only at readout. Separate what a grid of cell centres
        // hides from changes accumulated while transporting the dye.
        const i = Math.min(NX - 1, Math.floor(point.x / DX));
        const j = Math.min(NY - 1, Math.floor(point.y / DX));
        raster.add((i + 0.5) * DX, (j + 0.5) * DX, 1);
      }
    }
    return {
      line: curve(line, false, cut, counts(line)),
      rim: curve(rim, true, cut, counts(rim)),
      patch: { ...counts(patch), ...cloud.read(), raster: raster.read() },
    };
  }
  return { read, positions };
}

// line is the first column to the right of the measuring face. The
// launch defaults stay fixed in metres when the grid is refined.
// Pass afterSpill to the water from the dose tick onwards. Read on
// the same dates as the bottle, including once before the first push.
export function witness({
  x = 166 * L / 192,
  y = 20.5 * L / 192,
  radius = 0.06,
  line = Math.max(1, Math.min(NX - 1, Math.round(x / DX))),
  side = 48,
  samples = 128,
  diameter = 'x',
} = {}) {
  if (
    ![x, y, radius].every(Number.isFinite) || radius <= 0 ||
    !Number.isInteger(line) || line <= 0 || line >= NX ||
    !Number.isSafeInteger(side) || side < 2 || !Number.isSafeInteger(samples) || samples < 4 ||
    (diameter !== 'x' && diameter !== 'y')
  ) {
    throw new RangeError('Choose a disk, interior column face, diameter and sample counts');
  }
  const launch = { x, y, radius, side, samples, diameter, cut: line * DX };
  const top = new Traces(), half = new Upper();
  const surface = release(top, launch), upper = release(half, launch);
  return {
    afterSpill(pool, dt) {
      top.afterSpill(pool, dt);
      half.afterSpill(pool, dt);
    },
    // Return copies in launch order. A null slot breaks a line.
    positions() {
      return { surface: surface.positions(), upper: upper.positions() };
    },
    read(dye, escaped = 0) {
      return {
        surface: surface.read(),
        upper: upper.read(),
        bottle: dye === undefined ? null : inventory(dye, escaped, launch),
      };
    },
  };
}
