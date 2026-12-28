// A third vertical mode on a private branch. The ordinary pool stores
// two moments. Here one extra signed coefficient rides the mass flux.
import { clock, fast, surfaceVelocity } from '../motion.js';
import { DT, DX, mixingAt, NX, NY, Pool } from './fluid.js';
import { amplitudes, fifthContrast, fifthCurrent, fifthDecay, fifthReflect, fifthShift } from './reading.js';

export class Extended extends Pool {
  constructor() {
    super();
    this.extra = new Float64Array(NX * NY);
    this.stage.extra = new Float64Array(NX * NY);
  }
  // A spill removes its share of h*q, leaving the specific q unchanged.
  // The hand and layer exchange change the two stored moments alone.
  mix(dt) {
    super.mix(dt);
    for (let k = 0; k < this.extra.length; k++) {
      const q = this.extra[k];
      if (!q) {
        continue;
      }
      const h = this.h[k], t = clock(mixingAt(k), dt, h), e5 = fifthDecay(t);
      const dm = fifthShift(h * q, fast(t), e5);
      this.my[k] += dm;
      this.sy[k] = fifthContrast(this.sy[k], dm);
      this.extra[k] *= e5;
    }
  }
}

// Per unit horizontal area and density, for the y component only. This
// includes the velocity variation *within* each half of the column.
function read(p, k) {
  const h = p.h[k], mean = p.my[k] / h, s = p.sy[k] / h;
  const { a, b } = amplitudes(mean, s), q = p.extra?.[k] ?? 0;
  return {
    h,
    mean,
    contrast: s,
    upper: mean + s,
    lower: mean - s,
    q,
    surface: fifthCurrent(surfaceVelocity(mean, s), q),
    kinetic: h / 4 * (a * a + (b + 3 * q) ** 2 + (5 * q) ** 2),
  };
}

function compare(base, edited, k) {
  const original = read(base, k), alternative = read(edited, k);
  const gap = {};
  for (const key in original) {
    gap[key] = alternative[key] - original[key];
  }
  return { tick: base.tick, original, alternative, gap };
}

// Prepare the crest with two ordinary strokes. The edit acts on the y
// profile in a disk. Keep both moments and the profile energy everywhere.
export function fifth({ radius = 0.45, push = true, ticks = 60 } = {}) {
  if (
    !(Number.isFinite(radius) && radius >= 0 && Number.isSafeInteger(ticks) &&
      ticks >= 0 && typeof push === 'boolean')
  ) {
    throw new RangeError('Use a radius in metres, whole ticks and a boolean push');
  }
  const i = 93, j = 36, k = i + j * NX;
  const base = new Pool(), edited = new Extended();
  for (const p of [base, edited]) {
    p.hand.feed(0, 5, 0.72, true, 0);
    p.hand.feed(0.2, 5, 2, false, 0);
    p.hand.feed(0, 5, 4.28, true, 1);
    p.hand.feed(0.2, 5, 3, false, 1);
    for (let n = 0; n < 67; n++) {
      p.step();
    }
    if (push) {
      p.hand.feed(p.time, 4.2, 2.4, true);
      p.hand.feed(p.time + 0.2, 5.7, 1.5);
    }
  }
  let energyError = 0;
  for (let n = 0; n < edited.h.length; n++) {
    if (DX * Math.hypot(n % NX - i, Math.floor(n / NX) - j) > radius) {
      continue;
    }
    const h = edited.h[n];
    edited.extra[n] = fifthReflect(amplitudes(edited.my[n] / h, edited.sy[n] / h).b);
    energyError = Math.max(energyError, Math.abs(read(edited, n).kinetic - read(base, n).kinetic));
  }
  const initial = compare(base, edited, k);
  for (let n = 0; n < ticks; n++) {
    base.step();
    edited.step();
  }
  const t = clock(mixingAt(k), ticks * DT, initial.original.h);
  const isolated = fifthShift(initial.alternative.q, fast(t), fifthDecay(t));
  return { initial, energyError, isolated, finish: compare(base, edited, k) };
}
