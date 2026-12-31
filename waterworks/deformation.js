// deno run waterworks/deformation.js
// Prescribe transfers to the two tracers, bypassing the momentum solver.
// Coordinates below are in ordinary cells (10/192 m) about the pool centre.
import { DX, NX, NY } from '../site/freeboard/fluid.js';
import { footprint } from './dose.js';
import { transport } from './dye.js';
import { reconstruct } from './reconstruct.js';

const scale = NX / 192, cell = DX * scale, cells = NX * NY;
const field = () => new Float64Array(cells);
const marker = () => new Float64Array(2 * cells);
const index = (i, j) => i + NX / 2 + (j + NY / 2) * NX;
const radius = 3, area = Math.PI * radius ** 2;

function disk(x = 0, y = 0) {
  const dye = marker();
  const patch = footprint({
    x: 5 + x * cell,
    y: 2.5 + y * cell,
    radius: radius * cell,
    layer: 'upper',
  });
  for (const { index, fraction } of patch.cells) {
    dye[index] = fraction;
  }
  return dye;
}

// Exact circle cut by x = a + slope*y. Within a row insert every
// intersection of a side of the cell with (x - slope*y)^2 + y^2 = 9.
// Between cuts each bound on x is a constant or slope*y ± sqrt(9-y²).
function overlap(x, y, slope) {
  const end = y + 1 / scale, right = x + 1 / scale;
  const cuts = [y, end], norm = 1 + slope * slope;
  for (const face of [x, right]) {
    const square = norm * radius ** 2 - face * face;
    if (square <= 0) {
      continue;
    }
    const root = Math.sqrt(square);
    for (const point of [(slope * face - root) / norm, (slope * face + root) / norm]) {
      if (y < point && point < end) {
        cuts.push(point);
      }
    }
  }
  cuts.sort((a, b) => a - b);
  const half = (t) => Math.sqrt(radius ** 2 - t * t);
  const primitive = (t) => (t * half(t) + radius ** 2 * Math.asin(t / radius)) / 2;
  let total = 0;
  for (let i = 1; i < cuts.length; i++) {
    const a = cuts[i - 1], b = cuts[i], mid = (a + b) / 2;
    const leftEdge = slope * mid - half(mid), rightEdge = slope * mid + half(mid);
    if (right <= leftEdge || x >= rightEdge) {
      continue;
    }
    const sector = primitive(b) - primitive(a), axis = slope * mid * (b - a);
    const hi = right >= rightEdge ? axis + sector : right * (b - a);
    const lo = x <= leftEdge ? axis - sector : x * (b - a);
    total += hi - lo;
  }
  return total;
}

function sheared(fold) {
  const dye = marker();
  for (let j = -radius * scale; j < radius * scale; j++) {
    for (let i = -10 * scale; i < 10 * scale; i++) {
      dye[index(i, j)] = overlap(i / scale, j / scale, fold && j < 0 ? -3 : 3) / area;
    }
  }
  return dye;
}

function experiment(name) {
  const horizontal = (shift) => ({ alongX: true, shift });
  switch (name) {
    case 'shift':
      return { start: disk(), exact: disk(4.5), stages: [horizontal(() => 4.5)] };
    case 'stretch':
    case 'fold': {
      const fold = name === 'fold';
      const move = (y) => 3 * Math.min(radius, Math.max(-radius, fold ? Math.abs(y) : y));
      return { start: disk(), exact: sheared(fold), stages: [horizontal(move)] };
    }
    case 'rotate': {
      // Three exact shears give (x,y) ↦ (-y,x). The cutoff is outside
      // the exact patch at every stage and keeps both walls clear.
      const shift = (z) => Math.sign(z) * Math.max(0, Math.min(Math.abs(z), 12 - Math.abs(z)));
      const across = horizontal((y) => -shift(y));
      return { start: disk(1), exact: disk(0, 1), stages: [across, { alongX: false, shift }, across] };
    }
    default:
      throw new RangeError('Choose shift, rotate, stretch or fold');
  }
}

// The displacement is constant along each row or column across the
// exact patch. Taper the remote ends to zero flux at the walls and
// evolve depth there conservatively. Both layers have the same velocity.
function prescribe(sweep, stage, steps, sign) {
  const { alongX, shift } = stage;
  sweep.alongX = alongX;
  const width = alongX ? NX : NY, length = alongX ? NY : NX;
  const edge = (alongX ? 20 : 9) * scale;
  for (let j = 0; j < length; j++) {
    const v = sign * cell * shift((j + 0.5 - length / 2) / scale) / (steps * sweep.dt);
    for (let i = 0; i < width; i++) {
      const k = alongX ? j * NX + i : i * NX + j;
      sweep.mass[k] = v * Math.min(1, (i + 1) / edge, (width - 1 - i) / edge);
    }
  }
}

// Total variation distance for two 1 mg patches.
export function difference(a, b) {
  let error = 0;
  for (let k = 0; k < a.length; k++) {
    error += Math.abs(a[k] - b[k]);
  }
  return error / 2;
}

// RMS widths use cell centres, also for the exact reference. Contrast
// compares sum(V*c²) with that of the initial raster.
function measure(dye, target, h, initial) {
  let mass = 0, x = 0, y = 0, xx = 0, xy = 0, yy = 0, contrast = 0;
  let above = 0, moment = 0;
  const strip = [0, 0, 0];
  for (let k = 0; k < cells; k++) {
    const m = dye[k];
    if (!m) {
      continue;
    }
    const u = ((k % NX) + 0.5 - NX / 2) / scale;
    const v = (Math.floor(k / NX) + 0.5 - NY / 2) / scale;
    mass += m;
    x += m * u;
    y += m * v;
    xx += m * u * u;
    xy += m * u * v;
    yy += m * v * v;
    contrast += m * m / h[k];
    // Sample the gap and two arm cells at x in [6,7). In the
    // symmetric fold, twice the positive centroid gives the spacing.
    if (6 <= u && u < 7 && v > 0) {
      above += m;
      moment += m * v;
      if (v < 3) {
        strip[Math.floor(v)] += area * m;
      }
    }
  }
  x /= mass;
  y /= mass;
  xx = xx / mass - x * x;
  xy = xy / mass - x * y;
  yy = yy / mass - y * y;
  const delta = Math.hypot(xx - yy, 2 * xy);
  return {
    mass,
    x,
    y,
    varianceX: xx,
    major: Math.sqrt((xx + yy + delta) / 2),
    minor: Math.sqrt((xx + yy - delta) / 2),
    contrast: contrast / initial,
    error: difference(dye, target),
    strip,
    separation: above ? 2 * moment / above : null,
  };
}

// Each shear lasts 0.15 s and starts at 120 Hz on the ordinary grid.
// Keep the displacement fixed when subdividing time.
export function deformation(name, subdivisions = 1) {
  const steps = 18 * scale * subdivisions;
  if (!Number.isSafeInteger(subdivisions) || subdivisions < 1 || !Number.isSafeInteger(steps)) {
    throw new RangeError('Expected positive integer time subdivisions');
  }
  const { start, exact, stages } = experiment(name);
  const initial = start.reduce((sum, m) => sum + m * m, 0);
  const s = {
    dt: 0.15 / steps,
    h: field().fill(1),
    depth: field(),
    mass: field(),
    contrast: field(),
    excess: field(),
  };
  const reference = {
    turn: measure(exact, exact, s.h, initial),
    returned: measure(start, start, s.h, initial),
  };
  const donor = start.slice(), reconstructed = start.slice(), scratch = marker();
  function advance(stage, sign) {
    prescribe(s, stage, steps, sign);
    const stride = stage.alongX ? 1 : NX;
    for (let n = 0; n < steps; n++) {
      for (let k = 0; k < cells; k++) {
        // The last face in each row/column has zero flux.
        const left = k < stride ? 0 : s.mass[k - stride];
        s.depth[k] = s.h[k] + s.dt / DX * (left - s.mass[k]);
      }
      transport(donor, s, scratch);
      reconstruct(reconstructed, s, scratch);
      [s.h, s.depth] = [s.depth, s.h];
    }
  }
  for (const stage of stages) {
    advance(stage, 1);
  }
  const oldTurn = measure(donor, exact, s.h, initial);
  const newTurn = measure(reconstructed, exact, s.h, initial);
  for (const stage of stages.toReversed()) {
    advance(stage, -1);
  }
  return {
    exact: reference,
    donor: { turn: oldTurn, returned: measure(donor, start, s.h, initial), final: donor },
    reconstructed: {
      turn: newTurn,
      returned: measure(reconstructed, start, s.h, initial),
      final: reconstructed,
    },
  };
}

if (import.meta.main) {
  console.log('1 mg upper disk, radius 3 cells. Widths and spacing in 10/192 m cells.');
  console.log('Contrast relative to initial grid. Errors in mg (half the absolute difference).');
  const show = (x) => x.toFixed(6);
  for (const name of ['shift', 'rotate', 'stretch', 'fold']) {
    console.log(name.padEnd(15), 'major    minor    contrast error    back contrast/error');
    for (const [method, { turn, returned }] of Object.entries(deformation(name))) {
      const values = [turn.major, turn.minor, turn.contrast, turn.error, returned.contrast, returned.error];
      console.log(method.padEnd(15), ...values.map(show));
      if (name === 'fold') {
        console.log(
          ' '.repeat(15),
          'gap, inner, outer',
          ...turn.strip.map(show),
          'spacing',
          show(turn.separation),
        );
      }
    }
  }
}
