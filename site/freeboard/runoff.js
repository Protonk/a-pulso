import { BASE, CREST, L, REST, RIM, W } from './dimensions.js';
import { DT, DX, firstLane, G, NX, NY, Pool } from './fluid.js';

const { abs, min, max, sqrt, exp, floor, cos, sin } = Math;
export const CELL = .1, MARGIN = 4, COLS = 180, ROWS = 130;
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
    this.drag = field();
    this.solid = new Uint8Array(cells);
    for (let k = 0; k < cells; k++) {
      const i = k % COLS, j = floor(k / COLS);
      const x = (i + .5) * CELL - MARGIN, y = (j + .5) * CELL - MARGIN;
      const inside = x > -BASE && x < L + BASE && y > -BASE && y < W + BASE;
      this.solid[k] = inside || i === 0 || i === COLS - 1 || j === 0 || j === ROWS - 1;
      this.drag[k] = 1.65 + .65 * sin(171.03 * x + sin(y * 8.52) * 14.57);
    }
    this.wet = false;
    this.ring = { x: L + 1.07, y: 3.7, z: .106, angle: .16, u: 0, v: 0 };
  }
  deposit(x, y, vol, u, v) {
    const k = index(min(L + MARGIN - .15, max(.15 - MARGIN, x)), min(W + MARGIN - .15, max(.15 - MARGIN, y)));
    const dh = vol / patch;
    this.h[k] += dh;
    this.mx[k] += u * dh;
    this.my[k] += v * dh;
    this.wet = true;
  }
  advance(dt) {
    if (!this.wet) return;
    const { h, mx, my, next, px, py, solid, drag } = this;
    for (let k = COLS; k < cells - COLS; k++) {
      const d = h[k];
      if (!d) continue;
      const l = solid[k - 1] ? d : h[k - 1], r = solid[k + 1] ? d : h[k + 1];
      const b = solid[k - COLS] ? d : h[k - COLS], f = solid[k + COLS] ? d : h[k + COLS];
      const gravity = .5 * dt * G / CELL;
      const friction = exp(-dt * (drag[k] + .0012 / d));
      let u = (mx[k] / d + gravity * (l - r)) * friction;
      let v = (my[k] / d + gravity * (b - f)) * friction;
      const a = u > 0 ? k + 1 : k - 1, c = v > 0 ? k + COLS : k - COLS;
      if (solid[a]) u = 0;
      if (solid[c]) v = 0;
      const mobile = max(0, d - .00024);
      const share = mobile * min(dt / CELL, .88 / max(.001, abs(u) + abs(v)));
      const x = share * abs(u), y = share * abs(v), stay = d - x - y;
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
      const a = i * Math.PI / 8, x = cos(a) * .32, y = sin(a) * .32;
      const k = index(r.x + x, r.y + y);
      depth += this.h[k];
      mx += this.mx[k];
      my += this.my[k];
      torque += x * this.my[k] - y * this.mx[k];
    }
    const load = depth / 16;
    const lift = min(1, max(0, (load - .00055) / .0014));
    const coupling = 1 - exp(-dt * 6);
    r.u += coupling * (lift * mx / max(depth, 1e-8) - r.u);
    r.v += coupling * (lift * my / max(depth, 1e-8) - r.v);
    r.angle += dt * lift * torque / max(depth * .15, 1e-8);
    r.z = .106 + max(0, load - .001);
    r.x = min(L + MARGIN - .6, max(L + BASE + .46, r.x + r.u * dt));
    r.y = min(W + MARGIN - .6, max(.6 - MARGIN, r.y + r.v * dt));
  }
  get volume() {
    let sum = 0;
    for (let i = 0; i < cells; i++) sum += this.h[i];
    return sum * patch;
  }
}

// A packet gathers three ticks of discharge at one face. Even starting
// from zero speed, it clears the sloping lip and lands within 2.4 seconds.
export const LANES = 2 * (NX + NY), GROUP = 3, PERIOD = 96 * LANES, ACCEL = .45;
const bank = () => new Float64Array(PERIOD);
export const flight = sqrt(2 * CREST / G);
export function grain(n) {
  n = Math.imul(n ^ (n >>> 16), 0x7feb352d);
  n = Math.imul(n ^ (n >>> 15), 0x846ca68b);
  return ((n ^ (n >>> 16)) >>> 0) / 4294967296;
}
export const lengthOf = (side) => side % 2 ? NY : NX;
export class Runoff {
  constructor() {
    this.ground = new Ground();
    this.volume = bank();
    this.speed = bank();
    this.cross = bank();
    this.head = bank();
    this.hop = bank();
    this.splay = bank();
    this.born = bank();
    this.lip = bank();
    this.exit = bank();
    this.active = new Int32Array(PERIOD);
    this.count = 0;
    this.side = new Uint8Array(LANES);
    this.along = new Float64Array(LANES);
    for (let s = 0; s < 4; s++) {
      for (let i = 0; i < lengthOf(s); i++) {
        this.side[firstLane(s) + i] = s;
        this.along[firstLane(s) + i] = (i + .5) * DX;
      }
    }
  }
  emit(tick, side, j, vol, u, v, depth) {
    const k = (floor(tick / GROUP) * LANES + firstLane(side) + j) % PERIOD;
    const old = this.volume[k], total = old + vol;
    if (!old) {
      this.active[this.count++] = k;
      this.born[k] = tick * DT;
    }
    this.volume[k] = total;
    this.speed[k] = (old * this.speed[k] + vol * u) / total;
    this.cross[k] = (old * this.cross[k] + vol * v) / total;
    this.head[k] = (old * this.head[k] + vol * depth) / total;
    const lane = k % LANES;
    const lipSpeed = sqrt(this.speed[k] ** 2 + 2 * ACCEL * RIM);
    this.lip[k] = 2 * RIM / (this.speed[k] + lipSpeed);
    // Some energy is lost to the edge. Small changes in roughness across
    // the ceramic separate the film into fingers at the lip.
    this.exit[k] = lipSpeed * (.72 + .18 * grain(lane) + .10 * grain(k + 1));
    this.hop[k] = 0;
    this.splay[k] = 0;
  }
  advance(tick) {
    for (let i = this.count - 1; i >= 0; i--) {
      const k = this.active[i], lane = k % LANES;
      const t = tick * DT - this.born[k] - this.lip[k] - flight;
      if (t < this.hop[k]) continue;
      const s = this.side[lane], sign = s === 0 || s === 3 ? -1 : 1;
      const u = this.exit[k], v = this.cross[k];
      const along = this.along[lane] + (this.lip[k] + flight) * v;
      const out = RIM + flight * u;
      let vol = this.volume[k], spread = 0;
      const bounce = this.hop[k];
      if (this.hop[k] > 0) {
        spread = this.splay[k];
      } else if (grain(k + 5) < .33) {
        // A fraction of the impacting water rebounds, with reduced energy.
        this.hop[k] = flight * (.29 + .52 * grain(k + 13));
        this.splay[k] = (grain(k + 8) - .5) * 3;
        this.volume[k] = .22 * vol;
        vol -= this.volume[k];
      }
      const a = along + bounce * (v + spread), d = sign * (out + bounce * u);
      if (s % 2) this.ground.deposit((s === 1 ? L : 0) + d, a, vol, sign * u, v + spread);
      else this.ground.deposit(a, (s === 2 ? W : 0) + d, vol, v + spread, sign * u);
      if (this.hop[k] && !bounce) continue;
      this.volume[k] = 0;
      this.active[i] = this.active[--this.count];
    }
    if (tick % 3 === 0) this.ground.advance(3 * DT);
  }
  inventory(time) {
    let coping = 0, air = 0;
    for (let i = 0; i < this.count; i++) {
      const k = this.active[i];
      if (time - this.born[k] < this.lip[k]) coping += this.volume[k];
      else air += this.volume[k];
    }
    return { coping, air, ground: this.ground.volume };
  }
}

export class World extends Pool {
  constructor(crest = CREST) {
    super(crest);
    this.runoff = new Runoff();
    this.out = (s, j, q, u, v, d) => this.runoff.emit(this.tick, s, j, q, u, v, d);
  }
  step() {
    super.step();
    this.runoff.advance(this.tick);
  }
  inspect() {
    const stats = super.inspect(), water = this.runoff.inventory(this.time);
    const total = stats.mass + water.coping + water.air + water.ground;
    return { ...stats, ...water, total, error: total - L * W * REST };
  }
}
