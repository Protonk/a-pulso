import { CREST, L, W } from './dimensions.js';
import { DT } from './fluid.js';

// Project the triangles from the last draw onto z=0 along the viewing
// ray (x + dx*z, y + dy*z, z). Take the nearest visible intersection.
export function waterHeight(data, x, y, dx, dy) {
  if (!data) return null;
  let front = -Infinity;
  for (let i = 0; i < data.length; i += 21) {
    const a = data[i + 2], b = data[i + 9], c = data[i + 16];
    const ax = data[i] - dx * a - x, bx = data[i + 7] - dx * b - x, cx = data[i + 14] - dx * c - x;
    if (Math.min(ax, bx, cx) > 0 || Math.max(ax, bx, cx) < 0) continue;
    const ay = data[i + 1] - dy * a - y, by = data[i + 8] - dy * b - y, cy = data[i + 15] - dy * c - y;
    const u = bx * cy - by * cx, v = cx * ay - cy * ax, w = ax * by - ay * bx;
    if (Math.min(u, v, w) < 0 && Math.max(u, v, w) > 0) continue;
    const det = u + v + w;
    if (Math.abs(det) > 1e-12) front = Math.max(front, (u * a + v * b + w * c) / det);
  }
  // The two near walls hide water behind their coping.
  if (front === -Infinity || (front < CREST && (x + dx * CREST > L || y + dy * CREST > W))) return null;
  return front;
}

// Buffer one solver tick. Keep the spacing of coalesced samples, including
// a small backlog from the preceding frame.
export function sampleTime(time, elapsed, lastFrame, stamp) {
  return Math.max(0, time + elapsed + DT + Math.max(-.05, Math.min(.06, (stamp - lastFrame) * .001)));
}

// Clip the segment to the moving water. A fixed horizontal plane per wet
// leg maps screen travel to momentum. Passing waves cannot move the hand.
export class Contacts {
  constructor(view, feed) {
    this.view = view;
    this.feed = feed;
    this.slots = [null, null];
  }
  clear() {
    this.slots.fill(null);
  }
  down(id, t, x, y, stamp = t) {
    const slot = this.slots.indexOf(null);
    if (slot < 0) return false;
    const z = this.view.hit(x, y);
    this.slots[slot] = { id, slot, t, x, y, z, cadence: 1 / 60, down: stamp, travel: 0 };
    if (z !== null) this.feed(t, ...this.view.point(x, y, z), true, slot);
    return true;
  }
  up(id, t, x, y, stamp = t) {
    const c = this.slots.find(p => p?.id === id);
    if (!c) return;
    this.move(id, t, x, y);
    // A dropped frame can shorten the solver clock. Use real contact
    // duration for this decision, then record the result for replay.
    if (c.z !== null && stamp - c.down <= .25 && c.travel <= 2) {
      this.feed(Math.max(t, c.t), ...this.view.point(x, y, c.z), 'tap', c.slot);
    }
    this.end(id);
  }
  end(id) {
    const slot = this.slots.findIndex((c) => c?.id === id);
    if (slot >= 0) this.slots[slot] = null;
  }
  move(id, t, x, y) {
    const c = this.slots.find((p) => p?.id === id);
    if (!c || (x === c.x && y === c.y)) return;
    c.travel += Math.hypot(x - c.x, y - c.y);
    t = Math.max(t, c.t);
    const gap = t - c.t;
    if (gap > .075) {
      // After a hold, the first displacement took roughly one report
      // interval. Including the pause would turn a flick into a crawl.
      c.t = t - c.cadence;
      c.z = this.view.hit(c.x, c.y);
      if (c.z !== null) this.feed(c.t, ...this.view.point(c.x, c.y, c.z), true, c.slot);
    } else if (gap > .001) c.cadence = .75 * c.cadence + .25 * gap;

    const dx = x - c.x, dy = y - c.y;
    const startX = c.x, startY = c.y, startT = c.t;
    // A sparse report can cross the whole pool between two dry samples.
    const n = Math.ceil(Math.hypot(dx, dy) / 20);
    for (let i = 1; i <= n; i++) {
      const f = i / n;
      this.segment(c, startT + (t - startT) * f, startX + dx * f, startY + dy * f);
    }
  }
  segment(c, t, x, y) {
    const z = this.view.hit(x, y);
    if ((z === null) !== (c.z === null)) {
      let wet = z === null ? 0 : 1, dry = 1 - wet, edgeZ = z ?? c.z;
      for (let i = 0; i < 8; i++) {
        const mid = (wet + dry) * .5;
        const h = this.view.hit(c.x + (x - c.x) * mid, c.y + (y - c.y) * mid);
        if (h === null) dry = mid;
        else {
          wet = mid;
          edgeZ = h;
        }
      }
      const entering = c.z === null;
      if (entering) c.z = edgeZ;
      const point = this.view.point(c.x + (x - c.x) * wet, c.y + (y - c.y) * wet, c.z);
      this.feed(c.t + (t - c.t) * wet, ...point, entering, c.slot);
      if (!entering) c.z = null;
    }
    if (z !== null) this.feed(t, ...this.view.point(x, y, c.z), false, c.slot);
    c.x = x;
    c.y = y;
    c.t = t;
  }
}
