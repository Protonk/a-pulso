import { landing } from '../motion.js';
import { BASE, CREST, DROP, L, REST, RIM, W } from './dimensions.js';
import { DT, DX, firstLane, G, isEndWall, lengthOf, NX, NY, outward, Pool } from './fluid.js';

const { abs, min, max, sqrt, exp, floor, cos, sin } = Math;
export const CELL = 0.1, MARGIN = 4, COLS = 180, ROWS = 130;
const neighbours = [-1, 1, -COLS, COLS];
const cells = COLS * ROWS, patch = CELL * CELL;
const field = () => new Float64Array(cells);
const index = (x, y) => floor((x + MARGIN) / CELL) + COLS * floor((y + MARGIN) / CELL);

// Conservative donor transport on rough ground. A thin, pinned wet film
// stays in the inventory even after it ceases to flow.
class Ground {
  constructor() {
    this.h = field();
    this.mx = field();
    this.my = field();
    this.next = field();
    this.px = field();
    this.py = field();
    this.solid = new Uint8Array(cells);
    for (let k = 0; k < cells; k++) {
      const i = k % COLS, j = floor(k / COLS);
      const x = (i + 0.5) * CELL - MARGIN, y = (j + 0.5) * CELL - MARGIN;
      const inside = x > -BASE && x < L + BASE && y > -BASE && y < W + BASE;
      this.solid[k] = inside || i === 0 || i === COLS - 1 || j === 0 || j === ROWS - 1;
    }
    this.wet = false;
    this.ring = { x: L + 1.07, y: 3.7, z: 0.106, angle: 0.16, u: 0, v: 0 };
  }
  deposit(x, y, volume, u, v) {
    const k = index(
      min(L + MARGIN - 0.15, max(0.15 - MARGIN, x)),
      min(W + MARGIN - 0.15, max(0.15 - MARGIN, y)),
    );
    const dh = volume / patch;
    this.h[k] += dh;
    this.mx[k] += u * dh;
    this.my[k] += v * dh;
    this.wet = true;
    return k;
  }
  advance(dt) {
    if (!this.wet) {
      return;
    }
    const { h, mx, my, next, px, py, solid } = this;
    for (let k = COLS; k < cells - COLS; k++) {
      const d = h[k];
      if (!d) {
        continue;
      }
      const l = solid[k - 1] ? d : h[k - 1], r = solid[k + 1] ? d : h[k + 1];
      const b = solid[k - COLS] ? d : h[k - COLS], f = solid[k + COLS] ? d : h[k + COLS];
      const gravity = 0.5 * dt * G / CELL;
      const friction = exp(-dt * (1.65 + 0.0012 / d));
      let u = (mx[k] / d + gravity * (l - r)) * friction;
      let v = (my[k] / d + gravity * (b - f)) * friction;
      const a = u > 0 ? k + 1 : k - 1, c = v > 0 ? k + COLS : k - COLS;
      if (solid[a]) {
        u = 0;
      }
      if (solid[c]) {
        v = 0;
      }
      const mobile = max(0, d - 0.00024);
      const share = mobile * min(dt / CELL, 0.88 / max(0.001, abs(u) + abs(v)));
      const x = share * abs(u), y = share * abs(v);
      let stay = d - x - y;
      // A centred pressure gradient cannot see alternating deep and
      // shallow rows. Exchange mobile water across each face at a
      // fraction of the local wave speed. The four shares together
      // spend at most the 12% left by the donor step.
      const mix = min(0.03, 0.5 * dt / CELL * sqrt(G * mobile));
      for (const offset of neighbours) {
        const to = k + offset;
        if (solid[to] || d <= h[to]) {
          continue;
        }
        const amount = mix * min(mobile, d - h[to]);
        stay -= amount;
        next[to] += amount;
        px[to] += amount * u;
        py[to] += amount * v;
      }
      next[k] += stay;
      px[k] += stay * u;
      py[k] += stay * v;
      next[a] += x;
      px[a] += x * u;
      py[a] += x * v;
      next[c] += y;
      px[c] += y * u;
      py[c] += y * v;
    }
    this.h = next;
    this.mx = px;
    this.my = py;
    this.next = h.fill(0);
    this.px = mx.fill(0);
    this.py = my.fill(0);
    this.float(dt);
  }
  float(dt) {
    const r = this.ring;
    let depth = 0, mx = 0, my = 0, torque = 0;
    for (let i = 0; i < 16; i++) {
      const a = i * Math.PI / 8, x = cos(a) * 0.32, y = sin(a) * 0.32;
      const k = index(r.x + x, r.y + y);
      depth += this.h[k];
      mx += this.mx[k];
      my += this.my[k];
      torque += x * this.my[k] - y * this.mx[k];
    }
    const load = depth / 16;
    const lift = min(1, max(0, (load - 0.00055) / 0.0014));
    const coupling = 1 - exp(-dt * 6);
    r.u += coupling * (lift * mx / max(depth, 1e-8) - r.u);
    r.v += coupling * (lift * my / max(depth, 1e-8) - r.v);
    r.angle += dt * lift * torque / max(depth * 0.15, 1e-8);
    r.z = 0.106 + max(0, load - 0.001);
    r.x = min(L + MARGIN - 0.6, max(L + BASE + 0.46, r.x + r.u * dt));
    r.y = min(W + MARGIN - 0.6, max(0.6 - MARGIN, r.y + r.v * dt));
  }
  get volume() {
    let sum = 0;
    for (let i = 0; i < cells; i++) {
      sum += this.h[i];
    }
    return sum * patch;
  }
}

// One packet per face and tick. The sloping coping supplies g * DROP
// of specific energy, followed by free fall from its outer edge.
export const ACCEL = G * DROP / RIM, flight = sqrt(2 * (CREST - DROP) / G);
const longest = sqrt(2 * RIM / ACCEL) + flight;
export const LANES = 2 * (NX + NY), PERIOD = (Math.ceil(longest / DT) + 2) * LANES;
const bank = () => new Float64Array(PERIOD);
export { lengthOf };
export class Runoff {
  constructor() {
    this.ground = new Ground();
    this.volume = bank();
    this.speed = bank();
    this.cross = bank();
    this.head = bank();
    this.born = bank();
    this.lip = bank();
    this.exit = bank();
    this.active = new Int32Array(PERIOD);
    this.count = 0;
    this.side = new Uint8Array(LANES);
    this.along = new Float64Array(LANES);
    for (let side = 0; side < 4; side++) {
      for (let lane = 0; lane < lengthOf(side); lane++) {
        const face = firstLane(side) + lane;
        this.side[face] = side;
        this.along[face] = (lane + 0.5) * DX;
      }
    }
  }
  emit(tick, side, lane, volume, u, v, head) {
    const k = (tick * LANES + firstLane(side) + lane) % PERIOD;
    const old = this.volume[k], total = old + volume;
    if (!old) {
      this.active[this.count++] = k;
      this.born[k] = tick * DT;
    }
    this.volume[k] = total;
    this.speed[k] = (old * this.speed[k] + volume * u) / total;
    this.cross[k] = (old * this.cross[k] + volume * v) / total;
    this.head[k] = (old * this.head[k] + volume * head) / total;
    this.exit[k] = sqrt(this.speed[k] ** 2 + 2 * G * DROP);
    this.lip[k] = 2 * RIM / (this.speed[k] + this.exit[k]);
  }
  advance(tick, packets) {
    for (let i = this.count - 1; i >= 0; i--) {
      const k = this.active[i], face = k % LANES;
      if (tick * DT - this.born[k] < this.lip[k] + flight) {
        continue;
      }
      const side = this.side[face], sign = outward(side);
      const u = this.exit[k], v = this.cross[k], volume = this.volume[k];
      const along = landing(this.along[face], this.lip[k] + flight, v);
      const out = sign * (RIM + flight * u);
      const cell = isEndWall(side)
        ? this.ground.deposit((side === 1 ? L : 0) + out, along, volume, sign * u, v)
        : this.ground.deposit(along, (side === 2 ? W : 0) + out, volume, v, sign * u);
      packets?.arrive(k, cell, tick);
      this.volume[k] = 0;
      this.active[i] = this.active[--this.count];
    }
    if (tick % 3 === 0) {
      this.ground.advance(3 * DT);
    }
  }
  inventory(time) {
    let coping = 0, air = 0;
    for (let i = 0; i < this.count; i++) {
      const k = this.active[i];
      if (time - this.born[k] < this.lip[k]) {
        coping += this.volume[k];
      } else {
        air += this.volume[k];
      }
    }
    return { coping, air, ground: this.ground.volume };
  }
}

export class World extends Pool {
  constructor(crest = CREST) {
    super(crest);
    this.runoff = new Runoff();
    this.out = (side, lane, volume, u, v, head) =>
      this.runoff.emit(this.tick, side, lane, volume, u, v, head);
  }
  step(observer) {
    super.step(observer);
    // The optional observer matches a release to its actual receiving cell.
    this.packets?.depart(this);
    this.runoff.advance(this.tick, this.packets);
    this.packets?.report();
  }
  inspect() {
    const stats = super.inspect(), water = this.runoff.inventory(this.time);
    const total = stats.mass + water.coping + water.air + water.ground;
    return { ...stats, ...water, total, error: total - L * W * REST };
  }
}
