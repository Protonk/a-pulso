// Experimental four-face update. Both directions read the same water.
// Each face contributes once to each neighbour, before a single exchange
// between half-columns. No tracer enters this calculation.
import { DX, G, NX, NY, Pool } from '../site/freeboard/fluid.js';
import { Slabs } from '../site/freeboard/stress.js';
import { corner } from './torque.js';
import { exchange, massFlux, middle, normalFlux, shearFace, tangentFlux, waveSpeed } from '../site/motion.js';

const size = NX * NY;
const field = () => new Float64Array(size);
const faces = () => ({ mass: field(), contrast: field() });

// Polarize the fitted normal stress Q. In each half, the mean of u*v
// is (Q(u+v)-Q(u-v))/4 per unit depth. The ordinary tangent donor
// already accounts for the product of the two half means. Return just
// the missing covariance times depth, as a mean and half-difference.
export function covariance(h, mx, my, sx, sy) {
  const plus = Pool.normalStress(h, mx + my, sx + sy);
  const minus = Pool.normalStress(h, mx - my, sx - sy);
  return {
    mean: (plus.mean - minus.mean) / 4 - (mx * my + sx * sy) / h,
    contrast: (plus.contrast - minus.contrast) / 4 - (mx * sy + my * sx) / h,
  };
}

// Store the vertex at the bottom right of cell k. The right and
// bottom boundaries start at zero and are never written. Supply
// zero explicitly at top and left when reading a face.
function share(values, vertices) {
  for (let j = 0; j < NY - 1; j++) {
    for (let i = 0; i < NX - 1; i++) {
      const k = j * NX + i;
      vertices[k] = corner(values[k], values[k + 1], values[k + NX], values[k + NX + 1]);
    }
  }
}

// Positive faces use the ordinary pressure, shear and donor rules.
// At each end reflect both normal momenta. Water cannot cross a mirror,
// but the wall still exerts a force. Accumulate both momentum balances
// in stage, without changing the inputs for the other direction.
function collect(pool, alongX, face) {
  const { h, mx, my, sx, sy, stage } = pool;
  const length = alongX ? NX : NY, lines = alongX ? NY : NX;
  const stride = alongX ? 1 : NX, lineStride = alongX ? NX : 1;
  const normal = alongX ? mx : my, tangent = alongX ? my : mx;
  const shear = alongX ? sx : sy, cross = alongX ? sy : sx;
  const dn = alongX ? stage.mx : stage.my, dt = alongX ? stage.my : stage.mx;
  const ds = alongX ? stage.sx : stage.sy, dc = alongX ? stage.sy : stage.sx;
  const stress = pool.constructor.normalStress;
  let fastest = 0;
  for (let line = 0; line < lines; line++) {
    let k = line * lineStride;
    let speed = waveSpeed(G, h[k], normal[k] / h[k], shear[k] / h[k]);
    let left = stress(h[k], normal[k], shear[k]);
    let prevNormal = normalFlux(G, speed, h[k], h[k], -normal[k], normal[k], left.mean, left.mean);
    let prevShear = shearFace(speed, -shear[k], shear[k], left.contrast, left.contrast);
    let prevTangent = 0, prevCross = 0;
    for (let i = 0; i < length; i++, k += stride) {
      const wall = i === length - 1, next = wall ? k : k + stride;
      const a = h[k], b = h[next];
      const m = normal[k], M = wall ? -m : normal[next];
      const s = shear[k], S = wall ? -s : shear[next];
      const nextSpeed = waveSpeed(G, b, M / b, S / b);
      const right = wall ? left : stress(b, M, S);
      const u = Math.max(speed, nextSpeed);
      fastest = Math.max(fastest, u);

      const mass = massFlux(m, M, u, a, b), contrast = middle(s, S);
      face.mass[k] = mass;
      face.contrast[k] = contrast;
      const force = normalFlux(G, u, a, b, m, M, left.mean, right.mean);
      const difference = shearFace(u, s, S, left.contrast, right.contrast);
      const upper = tangentFlux(mass + contrast, a, b, tangent[k] + cross[k], tangent[next] + cross[next]);
      const lower = tangentFlux(mass - contrast, a, b, tangent[k] - cross[k], tangent[next] - cross[next]);
      let carried = upper + lower, split = upper - lower;
      // Same symmetric correction in x and y. Across a mirror the
      // normal velocity reverses so the two covariances cancel.
      if (pool.vertices && !wall) {
        const { mean, contrast } = pool.vertices;
        carried += middle(line ? mean[k - lineStride] : 0, mean[k]);
        split += middle(line ? contrast[k - lineStride] : 0, contrast[k]);
      } else if (pool.product && !wall) {
        carried += middle(pool.product.mean[k], pool.product.mean[next]);
        split += middle(pool.product.contrast[k], pool.product.contrast[next]);
      }
      dn[k] += prevNormal - force;
      ds[k] += prevShear - difference;
      dt[k] += prevTangent - carried;
      dc[k] += prevCross - split;
      prevNormal = force;
      prevShear = difference;
      prevTangent = carried;
      prevCross = split;
      speed = nextSpeed;
      left = right;
    }
  }
  return fastest;
}

function outward(left, right, far, near) {
  return Math.max(0, -left) + Math.max(0, right) + Math.max(0, -far) + Math.max(0, near);
}

function advance(pool, record) {
  const { h, mx, my, sx, sy, stage } = pool;
  const { dt, x, y, excess } = record;
  const ratio = dt / DX;
  for (let k = 0; k < size; k++) {
    const l = k % NX ? x.mass[k - 1] : 0, r = x.mass[k];
    const f = k >= NX ? y.mass[k - NX] : 0, n = y.mass[k];
    const L = k % NX ? x.contrast[k - 1] : 0, R = x.contrast[k];
    const F = k >= NX ? y.contrast[k - NX] : 0, N = y.contrast[k];

    // These are twice the layer rates. Test all four outgoing shares
    // against the starting half, without borrowing incoming water.
    const upper = outward(l + L, r + R, f + F, n + N);
    const lower = outward(l - L, r - R, f - F, n - N);
    if (!(ratio * Math.max(upper, lower) <= h[k])) {
      throw new RangeError(`Overspent water donor at cell ${k}`);
    }
    const H = h[k] + ratio * ((l - r) + (f - n));
    const e = ratio * ((L - R) + (F - N));
    if (!(H > Math.abs(e) && Number.isFinite(H))) {
      throw new RangeError(`Invalid joint layer depth at cell ${k}`);
    }
    stage.h[k] = H;
    excess[k] = e;
    const m = mx[k] + ratio * stage.mx[k], q = my[k] + ratio * stage.my[k];
    stage.mx[k] = m;
    stage.my[k] = q;
    stage.sx[k] = exchange(H, m, sx[k] + ratio * stage.sx[k], e);
    stage.sy[k] = exchange(H, q, sy[k] + ratio * stage.sy[k], e);
    if (!Number.isFinite(m + q + stage.sx[k] + stage.sy[k])) {
      throw new RangeError(`Invalid joint momentum at cell ${k}`);
    }
  }
  h.set(stage.h);
  mx.set(stage.mx);
  my.set(stage.my);
  sx.set(stage.sx);
  sy.set(stage.sy);
}

// observer.joint receives a synchronous read-only view valid until the
// next substep. h and depth bracket horizontal motion in metres. The
// provisional layer depths are (depth ± excess)/2. mass and contrast
// are signed m²/s on the positive face at each cell.
export class JointPool extends Pool {
  constructor(crest, tickSeconds) {
    super(crest, tickSeconds);
    this.speed *= 2;
    this.record = { dt: 0, h: field(), depth: this.stage.h, excess: field(), x: faces(), y: faces() };
  }
  step(observer) {
    if (observer?.sweeps || this.extra) {
      throw new TypeError('JointPool needs a joint observer instead of split transfers');
    }
    this.hand.apply(this, this.time + this.tickSeconds);
    observer?.afterHand?.(this);
    this.flux = 0;
    this.cfl = 0;
    this.boundary.fill(0);
    let remaining = this.tickSeconds;
    const { stage, record } = this;
    while (remaining > 0) {
      stage.mx.fill(0);
      stage.my.fill(0);
      stage.sx.fill(0);
      stage.sy.fill(0);
      // Each axis can spend at most its maximum wave speed times h
      // per unit width in doubled layer rates. Budget their sum.
      if (this.product) {
        for (let k = 0; k < size; k++) {
          const c = covariance(this.h[k], this.mx[k], this.my[k], this.sx[k], this.sy[k]);
          this.product.mean[k] = c.mean;
          this.product.contrast[k] = c.contrast;
        }
        if (this.vertices) {
          share(this.product.mean, this.vertices.mean);
          share(this.product.contrast, this.vertices.contrast);
        }
      }
      const speed = collect(this, true, record.x) + collect(this, false, record.y);
      const dt = Math.min(remaining, 0.76 * DX / speed);
      if (!(dt > 0 && remaining - dt < remaining)) {
        throw new RangeError('Joint water clock cannot advance');
      }
      if (observer?.joint) {
        record.h.set(this.h);
      }
      record.dt = dt;
      advance(this, record);
      this.speed = speed;
      this.dt = dt;
      this.cfl = Math.max(this.cfl, dt / DX * speed);
      observer?.joint?.(record);
      observer?.afterTransport?.(this, dt);
      this.overtop(dt);
      observer?.afterSpill?.(this, dt);
      this.mix(dt);
      observer?.afterMix?.(this, dt);
      remaining -= dt;
    }
    this.tick++;
  }
}

// Complete the same tensor two ways. The first uses constant velocities
// within each half during transport. The second fits both components.
export class JointSlabs extends JointPool {
  static normalStress = Slabs.normalStress;
}

export class FittedPool extends JointPool {
  product = { mean: field(), contrast: field() };
}

// Only the within-half covariance uses the shared vertex rule.
// Keep the same donor, pressure, water budget and layer exchange.
export class CornerPool extends FittedPool {
  vertices = { mean: field(), contrast: field() };
}
