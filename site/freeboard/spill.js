// Recover the contrast left inside the rim at release. A tagged packet
// reports the ground cell where it landed and the first tick of arrival.
// No contrast, packet speed or exact landing coordinate goes to the reader.
import { CELL, COLS, LANES, lengthOf, MARGIN, PERIOD, ROWS, World } from './runoff.js';
import { CREST } from './dimensions.js';
import { DT, DX, firstLane, mixing, NX, NY } from './fluid.js';
import { clock, crossWeight, fast, middle, slow } from '../motion.js';
import { driftError, fraction, price, signError, spillContrast, spillRadius } from './reading.js';

const slack = 1e-12; // Assumed absolute allowance on each rounded observation.
const interiorBin = (side, bin) => bin >= 2 && bin < (side % 2 ? ROWS : COLS) - 2;

function landingSpeed({ side, lane, tick, landed, bin, mean, meanError, packet }) {
  if (
    ![side, lane, tick, landed, bin].every(Number.isSafeInteger) ||
    side < 0 || side > 3 || lane < 1 || lane >= lengthOf(side) - 1 ||
    !interiorBin(side, bin) || tick < 0 || landed - tick < 2 || landed - tick >= PERIOD / LANES ||
    !Number.isFinite(mean) || !Number.isFinite(meanError) || meanError < 0
  ) {
    throw new RangeError('Need a tagged noncorner emission, a measured mean and an unclamped landing');
  }
  // Match the tag against the slot observed at deposit. A valid slot
  // cannot establish identity if the entire label has been exchanged.
  if (packet !== (tick * LANES + firstLane(side) + lane) % PERIOD) {
    throw new RangeError('The packet slot disagrees with its release tag');
  }
  const travel = (landed - tick - 0.5) * DT;
  const dt = DT / 2 + Math.max(slack, 8 * Number.EPSILON * landed * DT);
  if (!(travel > dt)) {
    throw new RangeError('The clock no longer resolves this trip');
  }
  const shift = (bin + 0.5) * CELL - MARGIN - (lane + 0.5) * DX;
  const v = shift / travel;
  const dv = driftError(travel, v, CELL / 2 + slack, dt);
  return { v, dv, earliest: travel - dt };
}

// On the standard rim a late arrival limits both the loss and the mixing
// clock. The reader can discard both depths entirely. null is undecided.
export function spillSign(record) {
  if (record.crest !== CREST) {
    throw new RangeError('Use the standard rim for the sign test');
  }
  const { v, dv, earliest } = landingSpeed(record);
  const gap = v - record.mean, tolerance = signError(record.mean, record.meanError, dv);
  const sign = earliest >= 0.9 && Math.abs(gap) > tolerance ? Math.sign(gap) : null;
  return { asOfTick: record.tick + 1, receivedTick: record.landed, sign };
}

export function decodeSpill(record) {
  const { depth, lost, mean, meanError } = record;
  if (![depth, lost].every(Number.isFinite) || !(lost > 0 && lost <= depth)) {
    throw new RangeError('Invalid release depths');
  }
  const { v, dv } = landingSpeed(record);
  // Treat remaining and lost depths as known. The mixing clock is the
  // one local coast immediately after this single release.
  const t = clock(mixing, DT, depth), a = slow(t), b = fast(t);
  const c = middle(a, b), d = crossWeight(a, b), r = fraction(depth, lost);
  const s = spillContrast(c, d, r, mean, v);
  const error = spillRadius(c, d, r, meanError, dv);
  const bound = price(meanError, error);
  if (![r, s, error, bound].every(Number.isFinite) || error < 0) {
    throw new RangeError('Unresolved landing');
  }
  return {
    asOfTick: record.tick + 1,
    receivedTick: record.landed,
    s,
    error,
    low: s - error,
    high: s + error,
    bound,
  };
}

// One packet slot per face and tick, reused only after landing. On a split
// tick the runoff can merge several emissions. Skip that whole tick.
export function watchSpill(world, receive, { signOnly = false, meanQuantum = 0.001 } = {}) {
  if (!(world instanceof World) || world.packets || typeof receive !== 'function') {
    throw new TypeError('Use an unobserved Freeboard world and a receiver');
  }
  if (!Number.isFinite(meanQuantum) || meanQuantum <= 0) {
    throw new RangeError('Use a positive mean spacing');
  }
  if (signOnly && world.crest !== CREST) {
    throw new RangeError('Use the standard rim for the sign test');
  }
  const pending = new Map(), arrivals = [];
  const listener = {
    depart(p) {
      if (p.dt !== DT) {
        return;
      }
      const tick = p.tick - 1, r = p.runoff;
      for (let j = 0; j < r.count; j++) {
        const k = r.active[j];
        if (r.born[k] !== tick * DT) {
          continue;
        }
        const slot = k % LANES, side = r.side[slot], lane = slot - firstLane(side);
        if (lane === 0 || lane === lengthOf(side) - 1) {
          continue;
        }
        const n = [lane, (lane + 1) * NX - 1, (NY - 1) * NX + lane, lane * NX][side];
        const mean = Math.round((side % 2 ? p.my[n] : p.mx[n]) / p.h[n] / meanQuantum) * meanQuantum;
        const tag = { side, lane, tick, crest: p.crest, mean, meanError: meanQuantum / 2 + slack };
        pending.set(k, signOnly ? tag : { ...tag, depth: p.h[n], lost: r.volume[k] / (DX * DX) });
      }
    },
    arrive(k, cell, landed) {
      const packet = pending.get(k);
      if (!packet) {
        return;
      }
      pending.delete(k);
      const bin = packet.side % 2 ? Math.floor(cell / COLS) : cell % COLS;
      if (!interiorBin(packet.side, bin)) {
        return;
      }
      arrivals.push({ ...packet, packet: k, bin, landed });
    },
    report() {
      // Finish all deposits before giving control to the experimenter.
      if (!arrivals.length) {
        return;
      }
      for (const record of arrivals.splice(0)) {
        if (world.packets !== listener) {
          break;
        }
        receive({ record, ...(signOnly ? spillSign(record) : decodeSpill(record)) });
      }
    },
  };
  world.packets = listener;
  return () => {
    if (world.packets === listener) {
      delete world.packets;
    }
    pending.clear();
  };
}

// The two strokes of the release experiment, with the original layers.
// All packets from this run have had time to land by five seconds.
export function spill({ straight = false, ...options } = {}) {
  const world = new World(), readings = [];
  const stop = watchSpill(world, (row) => readings.push(row), options);
  const [x, to, delay] = straight ? [5, 5, 1.35] : [3, 4, 0.95];
  world.hand.feed(0, x, 4, true);
  world.hand.feed(0.32, to, 1);
  world.hand.feed(delay, to, 1, true);
  world.hand.feed(delay + 0.32, x, 4);
  for (let i = 0; i < 600; i++) {
    world.step();
  }
  stop();
  return { world, readings };
}
