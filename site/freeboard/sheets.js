import { CREST, L, RIM, W } from './dimensions.js';
import { DT, DX, G } from './fluid.js';
import { ACCEL, flight, grain as hash, GROUP, LANES, PERIOD } from './runoff.js';

const { min, max, sqrt, abs } = Math;
const batch = GROUP * DT;
// Each short strip sweeps the actual parcel trajectory over its release
// interval. Connect successive releases until they separate into drops.
export function waterfall() {
  let data = new Float32Array(7 * 6 * 2048), offset = 0;
  let side, lane, flow, time;
  function vertex(a, d, z, shade, white) {
    if (offset + 7 > data.length) {
      const bigger = new Float32Array(data.length * 2);
      bigger.set(data);
      data = bigger;
    }
    data[offset++] = side % 2 ? (side === 1 ? L + d : -d) : a;
    data[offset++] = side % 2 ? a : (side === 2 ? W + d : -d);
    data[offset++] = z;
    data[offset++] = shade;
    data[offset++] = white;
    data[offset++] = 0;
    data[offset++] = 6;
  }
  const from = new Float64Array(3), to = new Float64Array(3), prev = new Float64Array(3);
  function trace(k, t, out) {
    const flight = max(0, t - flow.lip[k]);
    out[0] = flow.along[lane] + t * flow.cross[k];
    out[1] = flight > 0 ? RIM + flight * flow.exit[k] : t * (flow.speed[k] + .5 * ACCEL * t);
    out[2] = CREST + .006 + flow.head[k] * .32 / (1 + 3 * t) - .5 * G * flight * flight;
  }
  function drop(a, d, z, size, stretch, col) {
    // An octahedron, elongated along gravity.
    const dz = size * stretch;
    for (let j = 0; j < 4; j++) {
      const l = j === 0 ? size : j === 2 ? -size : 0, r = j === 1 ? size : j === 3 ? -size : 0;
      const shade = col + .09 * j;
      vertex(a + l, d + r, z, shade, 0);
      vertex(a - r, d + l, z, shade, 0);
      vertex(a, d, z + dz, shade, .8);
      vertex(a + l, d + r, z, shade, 0);
      vertex(a - r, d + l, z, shade, 0);
      vertex(a, d, z - dz, shade, 0);
    }
  }
  function strip(w, shade, foam) {
    const a = from[0], d = from[1], z = from[2], b = to[0], e = to[1], y = to[2];
    vertex(a - w, d, z, shade, 0);
    vertex(b - w, e, y, shade, foam);
    vertex(b + w, e, y, shade, foam);
    vertex(a - w, d, z, shade + .13, 0);
    vertex(a + w, d, z, shade + .13, 0);
    vertex(b + w, e, y, shade + .13, foam * .3);
  }
  return function build(pool) {
    flow = pool.runoff;
    time = pool.time;
    offset = 0;
    for (let i = 0; i < flow.count; i++) {
      const k = flow.active[i], age = time - flow.born[k];
      lane = k % LANES;
      side = flow.side[lane];
      const strength = min(1, sqrt(flow.volume[k] / .000017));
      const noise = hash(k + 3), variation = hash(lane + 19);
      const fall = max(0, age - flow.lip[k]);
      if (flow.hop[k]) {
        const t = fall - flight;
        trace(k, flow.lip[k] + flight, to);
        const size = .88 * Math.cbrt(flow.volume[k]);
        drop(
          to[0] + t * (flow.cross[k] + flow.splay[k]),
          to[1] + t * flow.exit[k],
          size + .5 * G * t * (flow.hop[k] - t),
          size,
          1.3,
          noise,
        );
        continue;
      }
      const w = DX * (.40 + .46 * strength) * min(1, strength * 3.2);
      if (w < .001) continue;
      trace(k, max(0, age - batch), from);
      trace(k, age, to);
      const older = (k + PERIOD - LANES) % PERIOD;
      let linked = false;
      if (flow.volume[older] && !flow.hop[older]) {
        trace(older, age, prev);
        if (abs(prev[2] - to[2]) < .57 && abs(prev[1] - to[1]) < .19 && prev[2] <= from[2]) {
          to.set(prev);
          linked = true;
        }
      }
      const shade = .15 + .33 * variation + .28 * noise;
      const foam = linked ? max(0, (noise - .76) * 3) : .72;
      if (fall > 0 && (!linked || strength < .31) && noise < .64) {
        drop(to[0], to[1], to[2], w * (.53 + .47 * noise), 1.3 + fall, shade);
      } else {
        strip(w, shade, foam);
      }
      if (fall > .04 && strength > .45 && noise > .68) {
        drop(
          to[0] + (variation - .5) * fall * .84,
          to[1] + fall * (noise - .42),
          to[2] + fall * (.14 + .72 * variation),
          w * (.45 + .35 * variation),
          1.9,
          shade,
        );
      }
      if (age <= batch + .0001) {
        const z = pool.height(
          side % 2 ? (side === 1 ? L : 0) : from[0],
          side % 2 ? from[0] : (side === 2 ? W : 0),
        );
        to.set(from);
        from[2] = max(CREST, z);
        from[1] = -.002;
        strip(w, shade, .46);
      }
    }
    return data.subarray(0, offset);
  };
}
