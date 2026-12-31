import { CREST, L, REST } from './dimensions.js';
import { amplitudes, contrastSquare, meanSquare } from './reading.js';
import {
  bilinear,
  clock,
  contactBlend,
  crossWeight,
  exchange,
  fast,
  massFlux,
  meanStep,
  middle,
  normalFlux,
  refill,
  shearFace,
  shearStep,
  slow,
  strokeChange,
  tangentFlux,
  tilt as strokeTilt,
  transport,
  waveSpeed,
  work as handWork,
} from '../motion.js';

export const NX = 192, NY = 96, DX = L / NX, DT = 1 / 120, G = 9.81;
const { min, max, sqrt, ceil, floor, abs } = Math;
const size = NX * NY, area = DX * DX;

// Walls run far, right, near, left. Lanes count from zero on each wall.
// A face is numbered around the entire rim, including both faces at a corner.
const firstFace = [0, NX, NX + NY, 2 * NX + NY];
const firstCell = [0, NX - 1, size - NX, 0];
export const firstLane = (side) => firstFace[side];
export const isEndWall = (side) => side === 1 || side === 3;
export const lengthOf = (side) => isEndWall(side) ? NY : NX;
export const outward = (side) => side === 0 || side === 3 ? -1 : 1;
export const rimCell = (side, lane) => firstCell[side] + lane * (isEndWall(side) ? NX : 1);

const array = () => new Float64Array(size);

// The four columns surrounding a sample, clamped at the wall.
export function stencil(x, y) {
  const a = max(0, min(NX - 1, x / DX - 0.5)), b = max(0, min(NY - 1, y / DX - 0.5));
  const i = min(floor(a), NX - 2), j = min(floor(b), NY - 2);
  return { k: i + NX * j, s: a - i, t: b - j };
}

export function interpolate(h, { k, s, t }) {
  return bilinear(s, t, h[k], h[k + 1], h[k + NX], h[k + NX + 1]);
}

// Fixed physics ticks. Drop excess wall time after a long interruption.
export function advance(elapsed, seconds, tick) {
  elapsed += min(0.075, max(0, seconds));
  while (elapsed + 1e-10 >= DT) {
    tick();
    elapsed -= DT;
  }
  return elapsed;
}

export const IMPULSE_LIMIT = 6.5, WORK_LIMIT = 3.3;
export const IMPULSE_TAPER = 2.3, WORK_TAPER = 1.3;
const TAIL_START = IMPULSE_LIMIT - 0.55;
const TIP_RESERVE = 0.15;
const STROKE_SCALE = 0.34;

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
      if (a.t >= t) {
        break;
      }
      if (b.begin) {
        if (b.begin === 'tap') {
          if (b.t > t) {
            break;
          }
          hand.tap(pool, b.x, b.y);
          hand.lastMotion = t;
        }
        this.start++;
        continue;
      }
      // Use one chord per tick. Intermediate samples locate the end
      // of the chord, but the event rate never multiplies the force.
      const x = a.x, y = a.y, start = a.t;
      let end = a;
      while (this.start + 1 < path.length) {
        const next = path[this.start + 1];
        if (next.begin) {
          break;
        }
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
        if (t - this.lastMotion > 0.075) {
          this.hx = nx;
          this.hy = ny;
        }
        const turn = 1 - (nx * this.hx + ny * this.hy);
        hand.turn = max(hand.turn, min(1, max(0, turn)));
        const weight = -Math.expm1(-min(0.075, max(0, end.t - start)) / 0.22);
        this.hx += weight * (nx - this.hx);
        this.hy += weight * (ny - this.hy);
        this.lastMotion = hand.lastMotion = t;
        const n = ceil(length / 0.075), speed = length / max(end.t - start, 0.00001);
        for (let j = 0; j < n; j++) {
          hand.push(
            pool,
            x + dx * (j + 0.5) / n,
            y + dy * (j + 0.5) / n,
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
  constructor(tilt = strokeTilt) {
    this.tilt = tilt;
    this.paths = [new Path(), new Path()];
    this.lastMotion = -Infinity;
    this.impulse = 0;
    this.supplied = 0;
    this.work = 0;
    this.totalImpulse = 0;
    this.totalSupplied = 0;
  }
  feed(t, x, y, action = false, contact = 0) {
    this.paths[contact].path.push({ t, x, y, begin: action });
  }
  apply(pool, t) {
    const impulseBefore = this.impulse, suppliedBefore = this.supplied;
    this.clipped = false;
    this.turn = 0;
    for (let i = 0; i < this.paths.length; i++) {
      this.paths[i].apply(pool, t, this);
    }
    this.totalImpulse += this.impulse - impulseBefore;
    this.totalSupplied += this.supplied - suppliedBefore;

    // Wait through normal gaps between pointer reports. Recharging
    // changes only what the next motion can do, never the water itself.
    const recovered = pool.tickSeconds * (t - this.lastMotion > 0.075 ? 7 : 12 * this.turn);
    this.impulse = max(0, this.impulse - recovered);
    this.supplied = max(0, this.supplied - recovered * WORK_LIMIT / IMPULSE_LIMIT);
  }
  // Stroke geometry and gain are fixed before any water is touched.
  footprint(speed) {
    const taper = min(
      1,
      (IMPULSE_LIMIT - this.impulse) / IMPULSE_TAPER,
      (WORK_LIMIT - this.supplied) / WORK_TAPER,
    );
    // Small movements engage a fingertip. A fast stroke couples to
    // a broad front. As the reserve runs low keep a narrow wake alive.
    const fine = max(0, 1 - speed / 6);
    const tail = max(0, min(1, (this.impulse - TAIL_START) / 0.32));
    const width = 1 - 0.72 * max(fine, tail);
    // When only the tip reserve remains, draw the footprint
    // in around the fingertip. Keep the pressure local as it fades.
    const remaining = max(0, IMPULSE_LIMIT - this.impulse);
    const narrow = max(0, min(1, (TIP_RESERVE - remaining) / 0.03));
    const radius = 1.92 * (width - 0.20 * narrow), reach = 0.82 * (width - 0.16 * narrow);
    const unscaledTarget = 1.10 * speed / (3.8 + speed);
    const broad = taper * (1 + 3.1 * fine * fine + 5 * tail);
    const tip = min(1, (WORK_LIMIT - this.supplied) / 0.5) * 1.6 * (remaining / TIP_RESERVE) ** 0.25;
    const grip = broad + narrow * (tip - broad);
    return { radius, reach, target: unscaledTarget / STROKE_SCALE, grip };
  }
  strength(ds, grip, f) {
    return -Math.expm1(-STROKE_SCALE * ds * grip * 1.9 * f * f * (1 + this.tilt * this.tilt));
  }
  // A brief press and release displaces water radially. Holding still
  // costs nothing. The ripple uses the same two-layer work and impulse
  // account as a drag, including work against any existing current.
  tap(pool, x, y) {
    const radius = 0.25, { h, mx, my, sx, sy } = pool;
    const { tilt } = this, norm = 1 + tilt * tilt;
    for (let j = max(0, floor((y - radius) / DX)); j < min(NY, ceil((y + radius) / DX)); j++) {
      for (let i = max(0, floor((x - radius) / DX)); i < min(NX, ceil((x + radius) / DX)); i++) {
        const a = (i + 0.5) * DX - x, b = (j + 0.5) * DX - y, r = Math.hypot(a, b);
        if (!r || r >= radius) {
          continue;
        }
        const k = j * NX + i, nx = a / r, ny = b / r;
        const v = (contactBlend(tilt, mx[k], sx[k]) * nx + contactBlend(tilt, my[k], sy[k]) * ny) / h[k];
        const f = r / radius, dv = 0.92 * f * (1 - f * f) ** 2;
        if (!this.charge(pool, k, nx, ny, v, norm, dv)) {
          return;
        }
      }
    }
  }
  charge(pool, k, nx, ny, v, norm, dv) {
    const impulse = pool.h[k] * dv, work = area * handWork(impulse, v, norm, dv);
    if (this.impulse + area * abs(impulse) > IMPULSE_LIMIT || this.supplied + max(0, work) > WORK_LIMIT) {
      this.clipped = true;
      return false;
    }
    this.impulse += area * abs(impulse);
    this.work += work;
    this.supplied += max(0, work);
    pool.mx[k] += impulse * nx;
    pool.my[k] += impulse * ny;
    pool.sx[k] += this.tilt * impulse * nx;
    pool.sy[k] += this.tilt * impulse * ny;
    return true;
  }
  push(pool, x, y, nx, ny, ds, speed) {
    if (this.impulse >= IMPULSE_LIMIT || this.supplied >= WORK_LIMIT) {
      this.clipped = true;
      return;
    }
    const { h, mx, my, sx, sy } = pool;
    const { tilt } = this;
    const norm = 1 + tilt * tilt;
    const { radius, reach, target, grip } = this.footprint(speed);
    const bottom = max(0, ceil((y - radius) / DX - 0.5)), top = min(NY - 1, floor((y + radius) / DX - 0.5));
    const left = max(0, ceil((x - radius) / DX - 0.5)), right = min(NX - 1, floor((x + radius) / DX - 0.5));
    for (let j = bottom; j <= top; j++) {
      for (let i = left; i <= right; i++) {
        const a = (i + 0.5) * DX - x, b = (j + 0.5) * DX - y;
        const along = (a * nx + b * ny) / reach, across = (a * ny - b * nx) / radius;
        const f = 1 - along * along - across * across;
        if (f <= 0) {
          continue;
        }
        // In the browser the hand follows the slow cosine. Charge the change
        // in both layers' kinetic energy, including the existing shear.
        const k = j * NX + i;
        const v = (contactBlend(tilt, mx[k], sx[k]) * nx + contactBlend(tilt, my[k], sy[k]) * ny) / h[k];
        const dv = strokeChange(this.strength(ds, grip, f), target, v, norm);
        if (!this.charge(pool, k, nx, ny, v, norm, dv)) {
          return;
        }
      }
    }
  }
}

// Each sweep uses coordinates along and across a row. The normal and
// tangential momenta have matching half-differences between the layers.
function sweep(from, to, alongX, ratio, normalStress, record) {
  const lineLength = alongX ? NX : NY, lines = alongX ? NY : NX;
  const stride = alongX ? 1 : NX, lineStride = alongX ? NX : 1;
  const normal = alongX ? from.mx : from.my;
  const tangent = alongX ? from.my : from.mx;
  const shear = alongX ? from.sx : from.sy;
  const cross = alongX ? from.sy : from.sx;
  const outNormal = alongX ? to.mx : to.my;
  const outTangent = alongX ? to.my : to.mx;
  const outShear = alongX ? to.sx : to.sy;
  const outCross = alongX ? to.sy : to.sx;

  for (let row = 0; row < lines; row++) {
    let k = row * lineStride;
    let h = from.h[k], m = normal[k], s = shear[k];
    let tangentMean = tangent[k], tangentShear = cross[k];
    let speed = waveSpeed(G, h, m / h, s / h);
    let stress = normalStress(h, m, s);

    // Both walls use the interior pressure calculation, even at rest.
    let prevMass = 0, prevContrast = 0, prevTangent = 0, prevCross = 0, prevExtra = 0;
    let prevNormal = normalFlux(G, speed, h, h, -m, m, stress.mean, stress.mean);
    let prevShear = shearFace(speed, -s, s, stress.contrast, stress.contrast);

    for (let i = 0; i < lineLength; i++) {
      const wall = i === lineLength - 1;
      const next = wall ? k : k + stride;
      const nextH = from.h[next], nextM = wall ? -m : normal[next], nextS = wall ? -s : shear[next];
      const nextTangentMean = tangent[next], nextTangentShear = cross[next];
      const nextSpeed = waveSpeed(G, nextH, nextM / nextH, nextS / nextH);
      const nextStress = wall ? stress : normalStress(nextH, nextM, nextS);
      const faceSpeed = max(speed, nextSpeed);

      const mass = massFlux(m, nextM, faceSpeed, h, nextH);
      const contrast = middle(s, nextS);
      const normalFlow = normalFlux(G, faceSpeed, h, nextH, m, nextM, stress.mean, nextStress.mean);
      const shearFlow = shearFace(faceSpeed, s, nextS, stress.contrast, nextStress.contrast);

      // Tangential momentum travels with the donor in each layer.
      const upper = tangentFlux(
        mass + contrast,
        h,
        nextH,
        tangentMean + tangentShear,
        nextTangentMean + nextTangentShear,
      );
      const lower = tangentFlux(
        mass - contrast,
        h,
        nextH,
        tangentMean - tangentShear,
        nextTangentMean - nextTangentShear,
      );
      const tangentFlow = upper + lower, crossFlow = upper - lower;

      const depth = transport(h, ratio, prevMass, mass);
      const movedNormal = transport(m, ratio, prevNormal, normalFlow);
      const movedTangent = transport(tangentMean, ratio, prevTangent, tangentFlow);
      const movedShear = transport(s, ratio, prevShear, shearFlow);
      const movedCross = transport(tangentShear, ratio, prevCross, crossFlow);

      // The layer depths are (depth ± excess)/2 before vertical exchange.
      const excess = transport(0, ratio, prevContrast, contrast);
      if (!(depth > abs(excess))) {
        throw new Error('Invalid layer depth');
      }
      if (record) {
        record.h[k] = h;
        record.depth[k] = depth;
        record.mass[k] = mass;
        record.contrast[k] = contrast;
        record.excess[k] = excess;
      }
      if (from.extra) {
        const extraFlux = mass * from.extra[mass > 0 ? k : next];
        to.extra[k] = (h * from.extra[k] + ratio * (prevExtra - extraFlux)) / depth;
        prevExtra = extraFlux;
      }
      to.h[k] = depth;
      outNormal[k] = movedNormal;
      outTangent[k] = movedTangent;
      outShear[k] = exchange(depth, movedNormal, movedShear, excess);
      outCross[k] = exchange(depth, movedTangent, movedCross, excess);

      prevMass = mass;
      prevContrast = contrast;
      prevNormal = normalFlow;
      prevShear = shearFlow;
      prevTangent = tangentFlow;
      prevCross = crossFlow;
      h = nextH;
      m = nextM;
      s = nextS;
      tangentMean = nextTangentMean;
      tangentShear = nextTangentShear;
      stress = nextStress;
      speed = nextSpeed;
      k += stride;
    }
  }
}

// The clock is ν(π/2)² dt / h². On ordinary tiles the slow mode
// decays at 0.09 / s at the resting depth.
export const mixing = 0.09 * REST * REST;

// One cell on the standard grid. Keep its footprint in metres when
// refining. The worn glaze changes the mixing rate without moving the bed.
const width = L / 192;
export const scuff = Object.freeze({ x: 17.5 * width, y: 1.5 * width, width });
const rates = array().fill(mixing);
for (let j = 0; j < NY; j++) {
  if (abs((j + 0.5) * DX - scuff.y) >= width / 2) {
    continue;
  }
  for (let i = 0; i < NX; i++) {
    if (abs((i + 0.5) * DX - scuff.x) < width / 2) {
      rates[i + NX * j] = 1.1 * mixing;
    }
  }
}
export const mixingAt = (k) => rates[k];

function maxSpeed(grid, alongX) {
  const h = grid.h, m = alongX ? grid.mx : grid.my, s = alongX ? grid.sx : grid.sy;
  let speed = 0;
  // max(|u+v|,|u-v|) = |u| + |v| for the two layer velocities.
  for (let i = 0; i < size; i++) {
    speed = max(speed, waveSpeed(G, h[i], m[i] / h[i], s[i] / h[i]));
  }
  return speed;
}

export class Pool {
  static normalStress(h, m, s) {
    const { a, b } = amplitudes(m / h, s / h);
    return { mean: h * meanSquare(a, b), contrast: h * contrastSquare(a, b) };
  }
  // The browser and runoff use DT. A bare pool can take shorter ticks
  // for comparisons at the same physical times.
  constructor(crest = CREST, tickSeconds = DT) {
    if (!(tickSeconds > 0 && tickSeconds <= DT)) {
      throw new RangeError('Invalid physics tick');
    }
    this.tickSeconds = tickSeconds;
    this.crest = crest;
    this.h = array().fill(REST);
    this.mx = array();
    this.my = array();
    this.sx = array();
    this.sy = array();
    this.stage = { h: array(), mx: array(), my: array(), sx: array(), sy: array() };
    this.hand = new Hand();
    this.tick = 0;
    this.speed = sqrt(G * REST);
    this.dt = tickSeconds;
    this.cfl = 0;
    this.flux = 0;
    this.boundary = new Float64Array(2 * (NX + NY));
    this.escaped = 0;
    this.out = null;
  }
  get time() {
    return this.tick * this.tickSeconds;
  }
  height(x, y) {
    return this.sample(this.h, x, y);
  }
  sample(h, x, y) {
    return interpolate(h, stencil(x, y));
  }
  step(observer) {
    const alongX = this.tick % 2 === 1;
    const sweeps = observer?.sweeps;
    this.hand.apply(this, this.time + this.tickSeconds);
    observer?.afterHand?.(this);
    this.flux = 0;
    this.cfl = 0;
    this.boundary.fill(0);
    let remaining = this.tickSeconds;
    while (remaining > 0) {
      const speed = maxSpeed(this, alongX);
      let dt = min(remaining, 0.76 * DX / speed);
      let across;
      // The first sweep can accelerate the second. Its scratch output
      // can safely be discarded before committing either flux or spill.
      for (;;) {
        sweep(this, this.stage, alongX, dt / DX, this.constructor.normalStress, sweeps?.first);
        across = maxSpeed(this.stage, !alongX);
        if (dt * across <= 0.76 * DX) {
          break;
        }
        dt = 0.75 * DX / across;
      }
      this.dt = dt;
      this.speed = max(speed, across);
      this.cfl = max(this.cfl, dt / DX * this.speed);
      sweep(this.stage, this, !alongX, dt / DX, this.constructor.normalStress, sweeps?.second);
      // Retries overwrite the first sweep's scratch record. Only the
      // accepted pair reaches the observer, before either corner send.
      sweeps?.accepted(alongX, dt);
      observer?.afterTransport?.(this, dt);
      this.overtop(dt);
      observer?.afterSpill?.(this, dt);
      this.mix(dt);
      observer?.afterMix?.(this, dt);
      remaining -= dt;
    }
    this.tick++;
  }
  // At fixed depth the two half-column averages determine one profile.
  // Evolve the first and third cosines together, then take averages again.
  mix(dt) {
    const { h, mx, my, sx, sy } = this;
    for (let i = 0; i < size; i++) {
      const t = clock(mixingAt(i), dt, h[i]);
      const a = slow(t), b = fast(t), c = middle(a, b), d = crossWeight(a, b);
      const x = mx[i], y = my[i];
      mx[i] = meanStep(c, d, x, sx[i]);
      my[i] = meanStep(c, d, y, sy[i]);
      sx[i] = shearStep(c, d, x, sx[i]);
      sy[i] = shearStep(c, d, y, sy[i]);
    }
  }
  // Dry downstream, broad-crested critical flow. Apply the discharge
  // after the mirror solve, so the rest of the wave still reflects.
  send(side, lane, dh, u, v, head) {
    const volume = dh * area;
    this.escaped += volume;
    this.flux += volume / this.tickSeconds;
    this.boundary[firstLane(side) + lane] += volume / this.tickSeconds;
    if (this.out) {
      this.out(side, lane, volume, u, v, head);
    }
  }
  overtop(dt, outletHead) {
    const { h, mx, my, sx, sy, crest } = this;
    for (let side = 0; side < 4; side++) {
      const end = isEndWall(side), sign = outward(side);
      const step = end ? NX : 1, n = lengthOf(side);
      let k = rimCell(side, 0);
      for (let lane = 0; lane < n; lane++, k += step) {
        const excess = h[k] - crest;
        if (excess <= 0) {
          continue;
        }
        // Process both faces of a corner at once, using the same head.
        const corner = lane === 0 || lane === n - 1;
        if (corner && end) {
          continue;
        }
        // An outlet experiment can change the critical flow. The water
        // available to both faces still belongs to the reflected column.
        const head = outletHead ? outletHead(excess, h[k]) : excess;
        const u = sqrt(2 * G * head / 3);
        const available = min(excess, h[k] / 2);
        const dh = min(corner ? available / 2 : available, dt / DX * (2 / 3) * head * u);
        // Only the upper layer spills. Refill half its loss from the
        // lower layer, carrying that water's actual momentum with it.
        const vx = (mx[k] + sx[k]) / h[k], vy = (my[k] + sy[k]) / h[k];
        this.send(side, lane, dh, u, end ? vy : vx, head);
        let px = dh * (end ? sign * u : vx), py = dh * (end ? vy : sign * u);
        if (corner) {
          this.send(lane === 0 ? 3 : 1, side === 0 ? 0 : NY - 1, dh, u, vy, head);
          px += dh * (lane === 0 ? -u : u);
          py += dh * vy;
        }
        const lost = corner ? 2 * dh : dh;
        sx[k] = refill(h[k], mx[k], sx[k], lost, px);
        sy[k] = refill(h[k], my[k], sy[k], lost, py);
        h[k] -= lost;
        mx[k] -= px;
        my[k] -= py;
      }
    }
  }
  inspect() {
    let mass = 0, energy = 0, shear = 0, high = 0, low = Infinity;
    const { h, mx, my, sx, sy, hand } = this;
    for (let k = 0; k < size; k++) {
      mass += h[k];
      high = max(high, h[k]);
      low = min(low, h[k]);
      shear += 0.5 * (sx[k] ** 2 + sy[k] ** 2) / h[k];
      energy += 0.5 * ((mx[k] ** 2 + my[k] ** 2) / h[k] + G * (h[k] - REST) ** 2);
    }
    return {
      time: this.time,
      mass: mass * area,
      energy: (energy + shear) * area,
      shearEnergy: shear * area,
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
      stableDt: 0.76 * DX / this.speed,
      impulse: hand.impulse,
      work: hand.work,
    };
  }
}
