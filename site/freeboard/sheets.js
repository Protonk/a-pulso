import { CREST, DROP, L, RIM, W } from './dimensions.js';
import { DT, DX, G, isEndWall } from './fluid.js';
import { ACCEL, LANES, PERIOD } from './runoff.js';

const { min, max, sqrt, abs } = Math;
// Variation affects only the highlights and breakup of the drawn sheet.
function hash(n) {
  n = Math.imul(n ^ (n >>> 16), 0x7feb352d);
  n = Math.imul(n ^ (n >>> 15), 0x846ca68b);
  return ((n ^ (n >>> 16)) >>> 0) / 4294967296;
}
// Each short strip sweeps the actual parcel trajectory over its release
// interval. Connect successive releases until they separate into drops.
export function waterfall() {
  let data = new Float32Array(7 * 6 * 2048), offset = 0;
  let side, face, flow, time;
  function vertex(a, d, z, shade, white) {
    if (offset + 7 > data.length) {
      const bigger = new Float32Array(data.length * 2);
      bigger.set(data);
      data = bigger;
    }
    data[offset++] = isEndWall(side) ? (side === 1 ? L + d : -d) : a;
    data[offset++] = isEndWall(side) ? a : (side === 2 ? W + d : -d);
    data[offset++] = z;
    data[offset++] = shade;
    data[offset++] = white;
    data[offset++] = 0;
    data[offset++] = 6;
  }
  const from = new Float64Array(3), to = new Float64Array(3), prev = new Float64Array(3);
  function trace(k, t, out) {
    const flight = max(0, t - flow.lip[k]);
    out[0] = flow.along[k % LANES] + t * flow.cross[k];
    out[1] = flight > 0 ? RIM + flight * flow.exit[k] : t * (flow.speed[k] + 0.5 * ACCEL * t);
    out[2] = CREST - DROP * min(1, out[1] / RIM) + 0.006 + flow.head[k] * 0.32 / (1 + 3 * t) -
      0.5 * G * flight * flight;
  }
  function drop(a, d, z, size, stretch, col) {
    // An octahedron, elongated along gravity.
    const dz = size * stretch;
    for (let j = 0; j < 4; j++) {
      const l = j === 0 ? size : j === 2 ? -size : 0, r = j === 1 ? size : j === 3 ? -size : 0;
      const shade = col + 0.09 * j;
      vertex(a + l, d + r, z, shade, 0);
      vertex(a - r, d + l, z, shade, 0);
      vertex(a, d, z + dz, shade, 0.8);
      vertex(a + l, d + r, z, shade, 0);
      vertex(a - r, d + l, z, shade, 0);
      vertex(a, d, z - dz, shade, 0);
    }
  }
  function strip(w, shade, foam, tip = w) {
    const a = from[0], d = from[1], z = from[2], b = to[0], e = to[1], y = to[2];
    vertex(a - tip, d, z, shade, 0);
    vertex(b - w, e, y, shade, foam);
    vertex(b + w, e, y, shade, foam);
    vertex(a - tip, d, z, shade + 0.13, 0);
    vertex(a + tip, d, z, shade + 0.13, 0);
    vertex(b + w, e, y, shade + 0.13, foam * 0.3);
  }
  // Reconstruct an interval at this face. Once it would take a long,
  // thin bridge to connect two releases, let their paths separate.
  function span(k, strength) {
    return DX * (0.8 + strength * (2.7 + hash(k + 41)));
  }
  function segment(k, age, strength, a, b) {
    trace(k, max(0, age - DT), a);
    trace(k, age, b);
    const older = (k + PERIOD - LANES) % PERIOD;
    if (!flow.volume[older]) {
      return false;
    }
    trace(older, age, prev);
    if (prev[2] > a[2] || a[2] - prev[2] > span(k, strength) || abs(prev[1] - b[1]) > DX) {
      return false;
    }
    b.set(prev);
    // Let a torn upper edge draw in along its own trajectory. Interior
    // edges stay fixed so that adjacent intervals still share a vertex.
    if (age > flow.lip[k]) {
      const next = (k + LANES) % PERIOD;
      if (flow.volume[next]) {
        trace(next, age - 2 * DT, prev);
      }
      if (!flow.volume[next] || prev[2] - a[2] > span(next, amount(next))) {
        const cut = 0.12 + 0.75 * hash(k + 75);
        for (let c = 0; c < 3; c++) {
          a[c] += cut * (b[c] - a[c]);
        }
      }
    }
    return true;
  }
  // A detached parcel represents a width and a release interval.
  // Sample once within it, keeping the same fraction as the drop falls.
  // Stretch the interval only as far as the preceding live trajectory.
  function bead(k, age, w, shade) {
    const fraction = hash(k + 803), older = (k + PERIOD - LANES) % PERIOD;
    trace(k, age - DT * fraction, to);
    if (flow.volume[older]) {
      trace(older, age, prev);
      if (prev[2] < from[2] && abs(prev[1] - from[1]) < DX) {
        for (let c = 0; c < 3; c++) {
          to[c] = from[c] + fraction * (prev[c] - from[c]);
        }
      }
    }
    drop(
      to[0] + DX * (hash(k + 351) - 0.5),
      to[1],
      to[2],
      w * (0.22 + 0.52 * hash(k + 3)),
      1.2 + 2 * hash(k + 19),
      shade,
    );
  }
  // Join neighbouring lanes along their trajectories, not across an
  // empty face. Shade shared vertices alike, including across ticks.
  const left = new Float64Array(3), right = new Float64Array(3);
  function adjacent(k, j, strength, age) {
    if (!flow.volume[j] || flow.born[k] !== flow.born[j] || flow.side[j % LANES] !== side) {
      return false;
    }
    const other = amount(j);
    if (min(strength, other) < 0.32) {
      return false;
    }
    // A loose row must not turn into a horizontal string of water.
    if (!segment(j, age, other, left, right) && age > flow.lip[j]) {
      return false;
    }
    const close = (a, b) =>
      abs(a[0] - b[0]) < 1.6 * DX && abs(a[1] - b[1]) < DX &&
      abs(a[2] - b[2]) < DX * (1.4 + strength + other);
    return close(from, left) && close(to, right);
  }
  function amount(k) {
    return min(1, sqrt(flow.volume[k] / (DT * 0.00068)));
  }
  function edge(p, index, foam) {
    const shade = 0.32 + 0.32 * hash(index + 51) + 0.09 * Math.cos(7 * p[2] + 0.8 * index);
    vertex(p[0], p[1], p[2], shade, foam);
  }
  return function build(pool) {
    flow = pool.runoff;
    time = pool.time;
    offset = 0;
    for (let i = 0; i < flow.count; i++) {
      const k = flow.active[i], age = time - flow.born[k];
      face = k % LANES;
      side = flow.side[face];
      const strength = amount(k), noise = hash(k + 3), variation = hash(face + 19);
      const fall = max(0, age - flow.lip[k]);
      const w = DX * (0.32 + 0.25 * strength) * min(1, strength * 3.2);
      if (w < 0.001) {
        continue;
      }
      const linked = segment(k, age, strength, from, to);
      const shade = 0.24 + 0.37 * variation + 0.13 * noise;
      if (!linked && fall > 0) {
        bead(k, age, w, shade);
      } else if (adjacent(k, k + 1, strength, age)) {
        const foam = linked ? 0.03 : 0.23;
        edge(from, face, 0);
        edge(to, face, foam);
        edge(right, face + 1, foam);
        edge(from, face, 0);
        edge(right, face + 1, foam);
        edge(left, face + 1, 0);
      } else if (!adjacent(k, k - 1, strength, age)) {
        if (fall > 0.025 && strength < 0.37) {
          bead(k, age, w, shade);
        } else {
          strip(w, shade, linked ? 0.08 : 0.42, fall > 0.025 ? w * 0.22 : w);
        }
      }
      if (age <= DT + 0.0001) {
        const z = pool.height(
          isEndWall(side) ? (side === 1 ? L : 0) : from[0],
          isEndWall(side) ? from[0] : (side === 2 ? W : 0),
        );
        to.set(from);
        from[2] = max(CREST, z);
        from[1] = -0.002;
        strip(w, shade, 0.46);
      }
    }
    return data.subarray(0, offset);
  };
}
