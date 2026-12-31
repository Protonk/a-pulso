// The endpoints of each short bright sliver travel independently with
// the signed surface current. The slivers have no mass or momentum.
import { clock, fastMean, slowMean, surfaceMean, surfaceVelocity } from '../motion.js';
import { DX, interpolate, mixingAt, NX, NY, stencil } from './fluid.js';
import { L, REST, W } from './dimensions.js';
import { random } from './model.js';

const pixels = 128;
export const WIDTH = L * pixels, HEIGHT = W * pixels;
const { abs, max, min, sqrt, floor } = Math;

export class Traces {
  constructor() {
    this.marks = [];
    this.drifters = [];
    this.next = 0;
    this.random = random(321);
    this.data = new Uint8Array(WIDTH * HEIGHT);
    this.sampled = new Uint8Array(NX * NY);
    this.meanX = new Float64Array(NX * NY);
    this.meanY = new Float64Array(NX * NY);
  }
  // Average the surface momentum over this column's actual viscous clock.
  column(p, k, dt) {
    if (this.sampled[k]) {
      return;
    }
    const t = clock(mixingAt(k), dt, p.h[k]);
    const first = slowMean(t), third = fastMean(t);
    this.meanX[k] = surfaceMean(first, third, p.mx[k], p.sx[k]);
    this.meanY[k] = surfaceMean(first, third, p.my[k], p.sy[k]);
    this.sampled[k] = 1;
  }
  move(p, tip, dt) {
    const site = stencil(tip.x, tip.y), k = site.k;
    this.column(p, k, dt);
    this.column(p, k + 1, dt);
    this.column(p, k + NX, dt);
    this.column(p, k + NX + 1, dt);
    const scale = dt / interpolate(p.h, site);
    tip.x += scale * interpolate(this.meanX, site);
    tip.y += scale * interpolate(this.meanY, site);
    return tip.x >= 0 && tip.x <= L && tip.y >= 0 && tip.y <= W;
  }
  // Called after each accepted transport and spill, just before mixing.
  // Tips sharing a column can reuse its integral for this substep only.
  afterSpill(p, dt) {
    const { marks, drifters } = this;
    if (!marks.length && !drifters.length) {
      return;
    }
    this.sampled.fill(0);
    let n = 0;
    for (const mark of marks) {
      mark.age += dt;
      if (mark.age >= mark.life || !this.move(p, mark.a, dt) || !this.move(p, mark.b, dt)) {
        continue;
      }
      marks[n++] = mark;
    }
    marks.length = n;
    n = 0;
    for (const point of drifters) {
      if (this.move(p, point, dt)) {
        drifters[n++] = point;
      }
    }
    drifters.length = n;
  }

  // New light is sampled once at the completed tick, including during replay.
  illuminate(p) {
    const marks = this.marks, rand = this.random;
    const { h, mx, my, sx, sy } = p;
    // Cycle through one ninth of the sites per tick. Light up a steep
    // gathering front, or the region where the top runs against the bulk.
    for (let j = 1 + p.tick % 3; j < NY - 1; j += 3) {
      for (let i = 1 + floor(p.tick / 3) % 3; i < NX - 1; i += 3) {
        const k = i + NX * j;
        const gx = (h[k + 1] - h[k - 1]) / (2 * DX), gy = (h[k + NX] - h[k - NX]) / (2 * DX);
        const slope = sqrt(gx * gx + gy * gy);
        if (slope < 0.018 && h[k] < REST + 0.025) {
          continue;
        }
        const u = surfaceVelocity(mx[k], sx[k]), v = surfaceVelocity(my[k], sy[k]);
        const oppose = max(0, -(u * mx[k] + v * my[k]) / (h[k] * h[k]));
        const compression = (
          surfaceVelocity(mx[k - 1], sx[k - 1]) / h[k - 1] -
          surfaceVelocity(mx[k + 1], sx[k + 1]) / h[k + 1] +
          surfaceVelocity(my[k - NX], sy[k - NX]) / h[k - NX] -
          surfaceVelocity(my[k + NX], sy[k + NX]) / h[k + NX]
        ) / (2 * DX);
        const rise = max(0, h[k] - REST);
        const strength = min(
          1,
          max(0, compression - 0.12) * min(1, 4 * slope + 3 * rise) +
            7 * oppose + max(0, slope - 0.29) * 1.7,
        );
        if (strength < 0.025 || rand() > 0.23 * strength || marks.length >= 3600) {
          continue;
        }
        const x = (i + rand()) * DX, y = (j + rand()) * DX;
        const angle = Math.atan2(gx, -gy) + (rand() - 0.5) * 0.95;
        const size = 0.019 + 0.10 * rand() ** 2;
        const dx = size * Math.cos(angle), dy = size * Math.sin(angle);
        const a = { x: x - dx, y: y - dy }, b = { x: x + dx, y: y + dy };
        if (x < abs(dx) || x > L - abs(dx) || y < abs(dy) || y > W - abs(dy)) {
          continue;
        }
        marks.push({
          id: this.next++,
          a,
          b,
          age: 0,
          life: 0.42 + 0.68 * rand(),
          width: 0.011 + 0.020 * rand(),
          light: (0.42 + 0.58 * rand()) * (0.46 + 0.54 * strength),
        });
      }
    }
  }

  // Rasterize in metres, then drape the field over the same triangles
  // used for picking. Never draw a floating billboard over the coping.
  paint() {
    const data = this.data;
    data.fill(0);
    for (const { a, b, age, life, width, light, persistent } of this.marks) {
      const fade = persistent ? 1 : min(1, age * 18) * (1 - age / life);
      const x = pixels * 0.5 * (a.x + b.x), y = pixels * 0.5 * (a.y + b.y);
      const dx = pixels * 0.5 * (b.x - a.x), dy = pixels * 0.5 * (b.y - a.y);
      const r = pixels * width;
      const d2 = dx * dx + dy * dy;
      if (d2 < 0.01) {
        continue;
      }
      const extent = 1 / (sqrt(d2) * r);
      const x0 = max(0, floor(x - abs(dx) - r)), x1 = min(WIDTH - 1, x + abs(dx) + r);
      const y0 = max(0, floor(y - abs(dy) - r)), y1 = min(HEIGHT - 1, y + abs(dy) + r);
      for (let j = y0; j <= y1; j++) {
        for (let i = x0; i <= x1; i++) {
          const u = i + 0.5 - x, v = j + 0.5 - y;
          const side = abs(u * dy - v * dx) * extent, along = abs(u * dx + v * dy) / d2;
          const cover = min(1, (1 - side - along) * 2.8);
          if (cover > 0) {
            const k = j * WIDTH + i;
            data[k] = min(255, data[k] + 255 * cover * light * fade);
          }
        }
      }
    }
    return data;
  }
}
