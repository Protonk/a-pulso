import { CREST, L, W } from './dimensions.js';
import { DT } from './fluid.js';

// Project the triangles from the last draw onto z=0 along the viewing
// ray (x + dx*z, y + dy*z, z). Take the nearest visible intersection.
export function waterHeight(data, x, y, dx, dy) {
  if (!data) {
    return null;
  }
  let front = -Infinity;
  for (let i = 0; i < data.length; i += 21) {
    const a = data[i + 2], b = data[i + 9], c = data[i + 16];
    const ax = data[i] - dx * a - x, bx = data[i + 7] - dx * b - x, cx = data[i + 14] - dx * c - x;
    if (Math.min(ax, bx, cx) > 0 || Math.max(ax, bx, cx) < 0) {
      continue;
    }
    const ay = data[i + 1] - dy * a - y, by = data[i + 8] - dy * b - y, cy = data[i + 15] - dy * c - y;
    const u = bx * cy - by * cx, v = cx * ay - cy * ax, w = ax * by - ay * bx;
    if (Math.min(u, v, w) < 0 && Math.max(u, v, w) > 0) {
      continue;
    }
    const det = u + v + w;
    if (Math.abs(det) > 1e-12) {
      front = Math.max(front, (u * a + v * b + w * c) / det);
    }
  }
  // The two near walls hide water behind their coping.
  if (front === -Infinity || (front < CREST && (x + dx * CREST > L || y + dy * CREST > W))) {
    return null;
  }
  return front;
}

// Buffer one solver tick. Keep the spacing of coalesced samples, including
// a small backlog from the preceding frame.
export function sampleTime(time, backlog, lastFrameMs, eventTimeMs) {
  return Math.max(
    0,
    time + backlog + DT + Math.max(-0.05, Math.min(0.06, (eventTimeMs - lastFrameMs) * 0.001)),
  );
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
  down(id, t, x, y, eventSeconds = t) {
    const slot = this.slots.indexOf(null);
    if (slot < 0) {
      return false;
    }
    const z = this.view.hit(x, y);
    this.slots[slot] = { id, slot, t, x, y, z, cadence: 1 / 60, pressedAt: eventSeconds, travel: 0 };
    if (z !== null) {
      this.feed(t, ...this.view.point(x, y, z), true, slot);
    }
    return true;
  }
  up(id, t, x, y, eventSeconds = t) {
    const contact = this.slots.find((p) => p?.id === id);
    if (!contact) {
      return;
    }
    this.move(id, t, x, y);
    // A dropped frame can shorten the solver clock. Use real contact
    // duration for this decision, then record the result for replay.
    if (contact.z !== null && eventSeconds - contact.pressedAt <= 0.25 && contact.travel <= 2) {
      this.feed(Math.max(t, contact.t), ...this.view.point(x, y, contact.z), 'tap', contact.slot);
    }
    this.end(id);
  }
  end(id) {
    const slot = this.slots.findIndex((contact) => contact?.id === id);
    if (slot >= 0) {
      this.slots[slot] = null;
    }
  }
  move(id, t, x, y) {
    const contact = this.slots.find((p) => p?.id === id);
    if (!contact || (x === contact.x && y === contact.y)) {
      return;
    }
    const dx = x - contact.x, dy = y - contact.y;
    const distance = Math.hypot(dx, dy);
    contact.travel += distance;
    t = Math.max(t, contact.t);
    const gap = t - contact.t;
    if (gap > 0.075) {
      // After a hold, the first displacement took roughly one report
      // interval. Including the pause would turn a flick into a crawl.
      contact.t = t - contact.cadence;
      contact.z = this.view.hit(contact.x, contact.y);
      if (contact.z !== null) {
        this.feed(contact.t, ...this.view.point(contact.x, contact.y, contact.z), true, contact.slot);
      }
    } else if (gap > 0.001) {
      contact.cadence = 0.75 * contact.cadence + 0.25 * gap;
    }

    const startX = contact.x, startY = contact.y, startTime = contact.t;
    // A sparse report can cross the whole pool between two dry samples.
    const segments = Math.ceil(distance / 20);
    for (let i = 1; i <= segments; i++) {
      const fraction = i / segments;
      this.segment(
        contact,
        startTime + (t - startTime) * fraction,
        startX + dx * fraction,
        startY + dy * fraction,
      );
    }
  }
  segment(contact, t, x, y) {
    const z = this.view.hit(x, y);
    const wasWet = contact.z !== null;
    const isWet = z !== null;
    if (wasWet !== isWet) {
      let wet = isWet ? 1 : 0, dry = 1 - wet, edgeHeight = z ?? contact.z;
      for (let i = 0; i < 8; i++) {
        const midpoint = (wet + dry) * 0.5;
        const height = this.view.hit(
          contact.x + (x - contact.x) * midpoint,
          contact.y + (y - contact.y) * midpoint,
        );
        if (height === null) {
          dry = midpoint;
        } else {
          wet = midpoint;
          edgeHeight = height;
        }
      }
      const entering = isWet;
      if (entering) {
        contact.z = edgeHeight;
      }
      const point = this.view.point(
        contact.x + (x - contact.x) * wet,
        contact.y + (y - contact.y) * wet,
        contact.z,
      );
      this.feed(contact.t + (t - contact.t) * wet, ...point, entering, contact.slot);
      if (!entering) {
        contact.z = null;
      }
    }
    if (isWet) {
      this.feed(t, ...this.view.point(x, y, contact.z), false, contact.slot);
    }
    contact.x = x;
    contact.y = y;
    contact.t = t;
  }
}
