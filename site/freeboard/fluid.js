import { CREST, L, REST } from './dimensions.js';

export const NX = 192, NY = 96, DX = L / NX, DT = 1 / 120, G = 9.81;
const { min, max, sqrt, ceil, floor, abs } = Math;
const size = NX * NY, area = DX * DX;
export const firstLane = (side) => side === 0 ? 0 : side === 1 ? NX : side === 2 ? NX + NY : 2 * NX + NY;
const array = () => new Float64Array(size);

// Fixed physics ticks. Drop excess wall time after a long interruption.
export function advance(elapsed, seconds, tick) {
  elapsed += min(.075, max(0, seconds));
  while (elapsed + 1e-10 >= DT) {
    tick();
    elapsed -= DT;
  }
  return elapsed;
}

// Piecewise linear pointer path, in metres and simulation seconds. The clock
// clips segments at tick boundaries, even when multiple events share a frame.
class Path {
  constructor() {
    this.path = [];
    this.start = 0;
    this.lastMotion = -Infinity;
    this.hx = this.hy = 0;
  }
  apply(pool, t, hand) {
    const path = this.path;
    while (this.start + 1 < path.length) {
      const a = path[this.start], b = path[this.start + 1];
      if (a.t >= t) break;
      if (b.begin) {
        this.start++;
        continue;
      }
      // Use one chord per tick. Intermediate samples locate the end
      // of the chord, but the event rate never multiplies the force.
      const x = a.x, y = a.y, start = a.t;
      let end = a;
      while (this.start + 1 < path.length) {
        const next = path[this.start + 1];
        if (next.begin) break;
        if (next.t <= t) {
          this.start++;
          end = next;
          continue;
        }
        const fraction = (t - end.t) / (next.t - end.t);
        end.x += (next.x - end.x) * fraction;
        end.y += (next.y - end.y) * fraction;
        end.t = t;
        break;
      }
      const dx = end.x - x, dy = end.y - y, length = Math.hypot(dx, dy);
      if (length > 1e-9) {
        // Average heading along the recent trajectory. Reversing or
        // circling lets the hand steer again, even without lifting.
        const nx = dx / length, ny = dy / length;
        if (t - this.lastMotion > .075) {
          this.hx = nx;
          this.hy = ny;
        }
        const turn = 1 - (nx * this.hx + ny * this.hy);
        hand.turn = max(hand.turn, min(1, max(0, turn)));
        const weight = -Math.expm1(-min(.075, max(0, end.t - start)) / .22);
        this.hx += weight * (nx - this.hx);
        this.hy += weight * (ny - this.hy);
        this.lastMotion = hand.lastMotion = t;
        const n = ceil(length / .075), speed = length / max(end.t - start, .00001);
        for (let j = 0; j < n; j++) {
          hand.push(
            pool,
            x + dx * (j + .5) / n,
            y + dy * (j + .5) / n,
            nx,
            ny,
            length / n,
            speed,
          );
        }
      }
    }
    if (this.start > 256) {
      path.splice(0, this.start);
      this.start = 0;
    }
  }
}

// One shared reserve. Neither lifting nor adding contacts buys extra work.
// In a straight sweep the same two caps apply for its entire length.
export class Hand {
  constructor() {
    this.paths = [new Path(), new Path()];
    this.lastMotion = -Infinity;
    this.impulse = this.supplied = this.work = 0;
    this.totalImpulse = this.totalSupplied = 0;
  }
  feed(t, x, y, begin = false, contact = 0) {
    this.paths[contact].path.push({ t, x, y, begin });
  }
  apply(pool, t) {
    const before = this.impulse, positive = this.supplied;
    this.turn = 0;
    for (let i = 0; i < this.paths.length; i++) this.paths[i].apply(pool, t, this);
    this.totalImpulse += this.impulse - before;
    this.totalSupplied += this.supplied - positive;

    // Wait through normal gaps between pointer reports. Recharging
    // changes only what the next motion can do, never the water itself.
    const recovered = DT * (t - this.lastMotion > .075 ? 7 : 12 * this.turn);
    this.impulse = max(0, this.impulse - recovered);
    this.supplied = max(0, this.supplied - recovered * 3.3 / 6.5);
  }
  push(pool, x, y, nx, ny, ds, speed) {
    if (this.impulse >= 6.5 || this.supplied >= 3.3) return;
    const { h, mx, my } = pool;
    const taper = min(1, (6.5 - this.impulse) / 2.3, (3.3 - this.supplied) / 1.3);
    // Small movements engage a fingertip. A fast stroke couples to
    // a broad front. As the reserve runs low keep a narrow wake alive.
    const fine = max(0, 1 - speed / 6);
    const tail = max(0, min(1, (this.impulse - 5.95) / .32));
    const width = 1 - .72 * max(fine, tail);
    const radius = 1.92 * width, reach = .82 * width;
    const target = 1.10 * speed / (3.8 + speed);
    const grip = taper * (1 + 3.1 * fine * fine + 5 * tail);
    const bottom = max(0, ceil((y - radius) / DX - .5)), top = min(NY - 1, floor((y + radius) / DX - .5));
    const left = max(0, ceil((x - radius) / DX - .5)), right = min(NX - 1, floor((x + radius) / DX - .5));
    for (let j = bottom; j <= top; j++) {
      for (let i = left; i <= right; i++) {
        const a = (i + .5) * DX - x, b = (j + .5) * DX - y;
        const along = (a * nx + b * ny) / reach, across = (a * ny - b * nx) / radius;
        const f = 1 - along * along - across * across;
        if (f <= 0) continue;
        const k = j * NX + i, v = (mx[k] * nx + my[k] * ny) / h[k];
        const dv = -Math.expm1(-.34 * ds * grip * 1.9 * f * f) * (target / .34 - v);
        const impulse = h[k] * dv, work = area * impulse * (v + .5 * dv);
        if (this.impulse + area * abs(impulse) > 6.5 || this.supplied + max(0, work) > 3.3) return;
        this.impulse += area * abs(impulse);
        this.work += work;
        this.supplied += max(0, work);
        mx[k] += impulse * nx;
        my[k] += impulse * ny;
      }
    }
  }
}

// One flux per face, reused with opposite sign by the next cell. Rotate the
// momentum components and the memory strides for the second direction.
function sweep(h, m, t, depth, normal, tangent, n, lines, stride, step, ratio) {
  for (let row = 0; row < lines; row++) {
    let k = row * step;
    let a = h[k], b = m[k], d = t[k], u = b / a, c = sqrt(G * a);
    let mass = 0, pressure = .5 * G * a * a + b * (u - abs(u) - c), shear = 0;
    for (let i = 0; i < n; i++) {
      const r = i === n - 1 ? k : k + stride;
      const A = h[r], B = i === n - 1 ? -b : m[r], D = t[r], U = B / A, C = sqrt(G * A);
      const speed = max(abs(u) + c, abs(U) + C);
      const q = .5 * (b + B - speed * (A - a));
      const p = .5 * (b * u + B * U + .5 * G * (a * a + A * A) - speed * (B - b));
      const s = q * (q > 0 ? d / a : D / A);
      depth[k] = a + ratio * (mass - q);
      normal[k] = b + ratio * (pressure - p);
      tangent[k] = d + ratio * (shear - s);
      mass = q;
      pressure = p;
      shear = s;
      a = A;
      b = B;
      d = D;
      u = U;
      c = C;
      k += stride;
    }
  }
}

export class Pool {
  constructor(crest = CREST) {
    this.crest = crest;
    this.h = array().fill(REST);
    this.mx = array();
    this.my = array();
    this.h2 = array();
    this.mx2 = array();
    this.my2 = array();
    this.hand = new Hand();
    this.tick = 0;
    this.speed = sqrt(G * REST);
    this.dt = DT;
    this.cfl = 0;
    this.flux = 0;
    this.boundary = new Float64Array(2 * (NX + NY));
    this.escaped = 0;
    this.out = null;
  }
  get time() {
    return this.tick * DT;
  }
  height(x, y) {
    return this.sample(this.h, x, y);
  }
  sample(h, x, y) {
    const a = max(0, min(NX - 1, x / DX - .5)), b = max(0, min(NY - 1, y / DX - .5));
    const i = min(floor(a), NX - 2), j = min(floor(b), NY - 2);
    const k = i + NX * j, s = a - i, t = b - j;
    return (1 - t) * ((1 - s) * h[k] + s * h[k + 1]) + t * ((1 - s) * h[k + NX] + s * h[k + NX + 1]);
  }
  step() {
    const { h, mx, my, h2, mx2, my2, hand } = this;
    hand.apply(this, this.time + DT);
    let remaining = DT;
    this.flux = 0;
    this.boundary.fill(0);
    this.cfl = 0;
    let speed = 0;
    for (let i = 0; i < size; i++) speed = max(speed, max(abs(mx[i]), abs(my[i])) / h[i] + sqrt(G * h[i]));
    while (remaining > 0) {
      const dt = min(remaining, .76 * DX / speed);
      const ratio = dt / DX;
      this.dt = dt;
      this.speed = speed;
      this.cfl = max(this.cfl, ratio * speed);
      if (this.tick % 2) {
        sweep(h, mx, my, h2, mx2, my2, NX, NY, 1, NX, ratio);
        sweep(h2, my2, mx2, h, my, mx, NY, NX, NX, 1, ratio);
      } else {
        sweep(h, my, mx, h2, my2, mx2, NY, NX, NX, 1, ratio);
        sweep(h2, mx2, my2, h, mx, my, NX, NY, 1, NX, ratio);
      }
      this.overtop(dt);
      const drag = Math.exp(-dt * .09);
      speed = 0;
      for (let i = 0; i < size; i++) {
        mx[i] *= drag;
        my[i] *= drag;
        speed = max(speed, max(abs(mx[i]), abs(my[i])) / h[i] + sqrt(G * h[i]));
        if (!(h[i] > 0)) throw Error('Invalid pool depth');
      }
      remaining -= dt;
    }
    this.tick++;
  }
  // Dry downstream, broad-crested critical flow. Apply the discharge
  // after the mirror solve, so the rest of the wave still reflects.
  send(side, j, dh, u, v, head) {
    const volume = dh * area;
    this.escaped += volume;
    this.flux += volume / DT;
    this.boundary[firstLane(side) + j] += volume / DT;
    if (this.out) this.out(side, j, volume, u, v, head);
  }
  overtop(dt) {
    const { h, mx, my, crest } = this;
    for (let side = 0; side < 4; side++) {
      const end = side % 2, sign = side === 0 || side === 3 ? -1 : 1;
      const step = end ? NX : 1, n = end ? NY : NX;
      let k = side === 1 ? NX - 1 : side === 2 ? size - NX : 0;
      for (let j = 0; j < n; j++, k += step) {
        const head = h[k] - crest;
        if (head <= 0) continue;
        // Process both faces of a corner at once, using the same head.
        const corner = j === 0 || j === n - 1;
        if (corner && end) continue;
        const u = sqrt(2 * G * head / 3);
        const dh = min(corner ? head * .5 : head, dt / DX * (2 / 3) * head * u);
        const vx = mx[k] / h[k], vy = my[k] / h[k];
        this.send(side, j, dh, u, end ? vy : vx, head);
        h[k] -= dh;
        mx[k] -= dh * (end ? sign * u : vx);
        my[k] -= dh * (end ? vy : sign * u);
        if (corner) {
          this.send(j === 0 ? 3 : 1, side === 0 ? 0 : NY - 1, dh, u, vy, head);
          h[k] -= dh;
          mx[k] -= dh * (j === 0 ? -u : u);
          my[k] -= dh * vy;
        }
      }
    }
  }
  inspect() {
    let mass = 0, energy = 0, high = 0, low = Infinity;
    const { h, mx, my, hand } = this;
    for (let k = 0; k < size; k++) {
      mass += h[k];
      high = max(high, h[k]);
      low = min(low, h[k]);
      energy += .5 * ((mx[k] ** 2 + my[k] ** 2) / h[k] + G * (h[k] - REST) ** 2);
    }
    return {
      time: this.time,
      mass: mass * area,
      energy: energy * area,
      high,
      low,
      elevation: high - REST,
      supplied: hand.supplied,
      totalImpulse: hand.totalImpulse,
      totalSupplied: hand.totalSupplied,
      flux: this.flux,
      escaped: this.escaped,
      dt: this.dt,
      cfl: this.cfl,
      stableDt: .76 * DX / this.speed,
      impulse: hand.impulse,
      work: hand.work,
    };
  }
}
