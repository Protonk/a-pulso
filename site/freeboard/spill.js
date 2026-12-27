// Recover the contrast left inside the rim at release. A tagged packet
// reports the ground cell where it landed and the first tick of arrival.
// No contrast, packet speed or exact landing coordinate goes to the reader.
import { World, CELL, MARGIN, COLS, ROWS, LANES, lengthOf } from './runoff.js';
import { DT, DX, NX, NY, mixing, firstLane } from './fluid.js';
import { clock, slow, fast, middle, crossWeight } from '../motion.js';
import { fraction, driftError, spillContrast, spillRadius, price } from './reading.js';

const slack = 1e-12; // Assumed absolute allowance on each rounded observation.
const meanError = .0005 + slack;
const interiorBin = (side, bin) => bin >= 2 && bin < (side % 2 ? ROWS : COLS) - 2;

export function decodeSpill({ side, lane, tick, landed, bin, depth, lost, mean }) {
  if (![side, lane, tick, landed, bin].every(Number.isSafeInteger) ||
      side < 0 || side > 3 || lane < 1 || lane >= lengthOf(side) - 1 ||
      !interiorBin(side, bin) || tick < 0 || landed - tick < 2 ||
      ![depth, lost, mean].every(Number.isFinite) || !(lost > 0 && lost <= depth)) {
    throw new RangeError('Need one noncorner emission, a positive depth and an unclamped landing');
  }
  const travel = (landed - tick - .5) * DT;
  const shift = (bin + .5) * CELL - MARGIN - (lane + .5) * DX;
  const v = shift / travel;
  const dv = driftError(travel, v, CELL / 2 + slack, DT / 2 + slack);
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
  return { s, error, low: s - error, high: s + error, bound };
}

// One packet slot per face and tick, reused only after landing. On a split
// tick the runoff can merge several emissions. Skip that whole tick.
export function watchSpill(world, receive) {
  if (!(world instanceof World) || world.packets || typeof receive !== 'function') {
    throw new TypeError('Use an unobserved Freeboard world and a receiver');
  }
  const pending = new Map();
  const listener = {
    depart(p) {
      if (p.dt !== DT) return;
      const tick = p.tick - 1, r = p.runoff;
      for (let j = 0; j < r.count; j++) {
        const k = r.active[j];
        if (r.born[k] !== tick * DT) continue;
        const slot = k % LANES, side = r.side[slot], lane = slot - firstLane(side);
        if (lane === 0 || lane === lengthOf(side) - 1) continue;
        const n = [lane, (lane+1)*NX-1, (NY-1)*NX+lane, lane*NX][side];
        const depth = p.h[n], lost = r.volume[k] / (DX * DX);
        const mean = Math.round((side % 2 ? p.my[n] : p.mx[n]) / depth * 1000) / 1000;
        pending.set(k, { side, lane, tick, depth, lost, mean });
      }
    },
    arrive(k, cell, landed) {
      const packet = pending.get(k);
      if (!packet) return;
      pending.delete(k);
      const bin = packet.side % 2 ? Math.floor(cell / COLS) : cell % COLS;
      if (!interiorBin(packet.side, bin)) return;
      const record = { ...packet, bin, landed };
      receive({ record, ...decodeSpill(record) });
    },
  };
  world.packets = listener;
  return () => {
    if (world.packets === listener) delete world.packets;
    pending.clear();
  };
}

// The two strokes of the release experiment, with the original layers.
// All packets from this run have had time to land by five seconds.
export function spill() {
  const world = new World(), readings = [];
  const stop = watchSpill(world, row => readings.push(row));
  world.hand.feed(0, 5, 4, true);
  world.hand.feed(.32, 5, 1);
  world.hand.feed(1.35, 5, 1, true);
  world.hand.feed(1.35 + .32, 5, 4);
  for (let i = 0; i < 600; i++) world.step();
  stop();
  return { world, readings };
}
