// The browser console and the Node examples import this same entry point.
import { DT, Pool } from './fluid.js';
import { coast, fork, play, station, step } from './station.js';
import { contrastPrice } from './reading.js';
export { coast, DT, fork, play, Pool, station, step };
export { makeHoop } from './hoop.js';
export { makeBends } from './bends.js';
export { twoTaps } from './decision.js';
export { arrival } from './arrival.js';
export { crossing } from './crossing.js';
export { fifth } from './fifth.js';
export { stress } from './stress.js';
export { decodeTouch, touch } from './touch.js';
export { decodeSpill, spill, spillSign, watchSpill } from './spill.js';
export { paired } from './paired.js';
export { matched } from './matched.js';
export { exterior } from './exterior.js';
export { flightAt, flightInventory, release } from './flight.js';
export { sealedStrip, stripRun } from './sealed.js';
export { openStrip } from './wall.js';
export { OutletPool } from './outlet.js';
export { modeKick, modeRotorContact, sinePath } from './strip-contact.js';

export const strokes = Object.freeze({
  A: Object.freeze([5, 4, 1, 0.32]),
  B: Object.freeze([4.565, 0.919, 4.233, 0.257]),
});

// One straight stroke from rest. Times are rounded to the nearest tick
// for observations only. The hand still follows the specified duration.
export function trial(stroke = strokes.A, { at = 2.75, dt = DT, probe = station() } = {}) {
  const [x, start, end, duration] = stroke;
  if (![x, start, end, duration, at, dt].every(Number.isFinite) || duration <= 0 || dt <= 0 || at < 0) {
    throw new RangeError('Use finite coordinates, positive durations and a nonnegative observation time');
  }
  const pool = new Pool(undefined, dt);
  pool.hand.feed(0, x, start, true);
  pool.hand.feed(duration, x, end);
  const tape = probe.record(pool, Math.round(at / dt));
  return { pool, tape };
}

// Work on two private branches. Only the edited one changes its initial
// contrast. At the station the old tape is also played on the edited start.
export function compare(pool, { radius = 1, seconds = 0.5, probe = station() } = {}) {
  if (!Number.isFinite(seconds) || seconds < 0) {
    throw new RangeError('Expected nonnegative seconds');
  }
  const base = fork(pool), edited = probe.flip(pool, radius);
  const ticks = Math.round(seconds / pool.tickSeconds), duration = ticks * pool.tickSeconds;
  const original = probe.record(base, ticks), live = probe.record(edited, ticks);
  const p = original.initial, q = live.initial;
  const before = play(p, original.events), replay = play(q, original.events);
  const after = play(q, live.events);
  const rest = { m: 0, s: 0 };
  // Preserve both clocks, even when the live branch subdivides differently.
  const response = (tape) => play(rest, tape).m;
  const means = (tape) => response(tape.events.map((e) => ({ ...e, ds: 0 })));
  const contrasts = (tape) => response(tape.events.map((e) => ({ ...e, dm: 0 })));
  // Water.Station.mean_gap predicts the edited minus unedited mean.
  // Water.Station.reply splits the departure from that common recording.
  const change = {
    isolated: coast(q, duration).m - coast(p, duration).m,
    predicted: step({ m: 0, s: q.s - p.s }, before.clock).m,
    playback: replay.m - before.m,
    live: live.final.m - original.final.m,
    clock: step(q, after.clock).m - step(q, before.clock).m,
    means: means(live) - means(original),
    contrasts: contrasts(live) - contrasts(original),
    slope: response(live.slope.events) - response(original.slope.events),
  };
  const bound = contrastPrice(q.s - p.s);
  return { base, edited, original, live, before, replay, after, bound, change };
}
