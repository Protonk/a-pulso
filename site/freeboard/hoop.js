// Permeable beads on a rigid rotor. The pivot may take force but no
// moment about its centre. Mass and work are per unit water density.
import { contactBlend, strokeChange, surfaceVelocity, tilt, work } from '../motion.js';
import { DX, NX, NY } from './fluid.js';
import { L, W } from './dimensions.js';

const turn = 2 * Math.PI, area = DX * DX, norm = 1 + tilt * tilt;

function drive(speed) {
  if (!Number.isFinite(speed) || speed === 0 || Math.abs(speed) > 2) {
    throw new RangeError('Use a nonzero drive between -2 and 2 radians per second');
  }
  return speed;
}

// Call couple once immediately before pool.step(). Nothing is attached
// to the pool or to its hand. The browser uses the same interface as Node.
export function makeHoop({
  x = L / 2,
  y = W / 2,
  radius = 1.75,
  beads = 8,
  width = 0.24,
  inertia = 1.6,
  drag = 18,
  angle = 0,
  speed = turn / 6,
  mode = 'powered',
  ...unknown
} = {}) {
  if (Object.keys(unknown).length) {
    throw new TypeError('Unknown hoop option ' + Object.keys(unknown)[0]);
  }
  if (
    ![x, y, radius, width, inertia, drag, angle].every(Number.isFinite) ||
    !Number.isInteger(beads) || beads < 1 || beads > 64 || radius <= 0 ||
    width < DX || width > 0.6 || Math.min(x, L - x, y, W - y) < radius + width ||
    (beads > 1 && radius * Math.sin(Math.PI / beads) < width)
  ) {
    throw new RangeError('Fit 1–64 disjoint circular bead footprints inside the pool');
  }
  if (
    inertia < 0.01 || inertia > 100 || drag <= 0 || drag > 100 ||
    !['powered', 'free', 'locked'].includes(mode)
  ) {
    throw new RangeError('Use powered, free or locked, inertia in [.01,100] and drag in (0,100]');
  }
  speed = drive(speed);
  const start = angle % turn;
  let omega = mode === 'powered' ? speed : 0;
  let rotation = 0;
  let ticks = 0;
  let load = 0, shaft = 0;
  let shaftWork = 0, waterWork = 0, switchWork = 0;
  const centres = Array.from({ length: beads }, () => ({ x: 0, y: 0 }));
  function place(phase) {
    for (let i = 0; i < beads; i++) {
      const a = start + phase + i * turn / beads;
      centres[i].x = x + radius * Math.cos(a);
      centres[i].y = y + radius * Math.sin(a);
    }
    return centres;
  }
  function set(next, target) {
    switchWork += 0.5 * inertia * (target * target - omega * omega);
    mode = next;
    omega = target;
    // No completed interval in the new mode yet.
    shaft = 0;
    load = 0;
  }

  // Point readings in the direction of a positive turn. Offset is
  // measured in bead spacings. The patch force uses many cells instead.
  function sample(pool, offset = 0) {
    if (!Number.isFinite(offset)) {
      throw new RangeError('Use a finite offset in bead spacings');
    }
    return place(rotation + (offset % beads) * turn / beads).map(({ x: X, y: Y }) => {
      const h = pool.height(X, Y);
      const tangent = (u, v) =>
        ((X - x) * pool.sample(v, X, Y) -
          (Y - y) * pool.sample(u, X, Y)) / (h * radius);
      const m = tangent(pool.mx, pool.my), s = tangent(pool.sx, pool.sy);
      // Keep the interpolated depth and both moments together. A snapshot
      // can then go straight into coast() after the hoop has moved on.
      const contact = contactBlend(tilt, m, s);
      return {
        x: X,
        y: Y,
        h,
        m,
        s,
        mean: m,
        upper: m + s,
        lower: m - s,
        contact,
        surface: surfaceVelocity(m, s),
      };
    });
  }

  // A cell at offset (a,b) sees rigid velocity omega*T, T=(-b,a).
  // Its impulse dotted with T gives the moment about the axle.
  const cells = [];
  function couple(pool, record) {
    const { tickSeconds: dt, h, mx, my, sx, sy } = pool;
    let coupledInertia = 0, coupledMomentum = 0, count = 0;
    for (const bead of place(rotation + 0.5 * omega * dt)) {
      const left = Math.max(0, Math.floor((bead.x - width) / DX));
      const right = Math.min(NX, Math.ceil((bead.x + width) / DX));
      const bottom = Math.max(0, Math.floor((bead.y - width) / DX));
      const top = Math.min(NY, Math.ceil((bead.y + width) / DX));
      for (let j = bottom; j < top; j++) {
        for (let i = left; i < right; i++) {
          const cellX = (i + 0.5) * DX, cellY = (j + 0.5) * DX;
          const weight = 1 - ((cellX - bead.x) ** 2 + (cellY - bead.y) ** 2) / (width * width);
          if (weight <= 0) {
            continue;
          }
          const k = j * NX + i;
          cells[count] ??= {};
          const cell = cells[count++];
          cell.k = k;
          cell.tx = y - cellY;
          cell.ty = cellX - x;
          cell.u = contactBlend(tilt, mx[k], sx[k]) / h[k];
          cell.v = contactBlend(tilt, my[k], sy[k]) / h[k];
          cell.gain = -Math.expm1(-drag * dt * weight * weight);
          const coupledMass = area * h[k] * cell.gain / norm;
          coupledInertia += coupledMass * (cell.tx ** 2 + cell.ty ** 2);
          coupledMomentum += coupledMass * (cell.tx * cell.u + cell.ty * cell.v);
        }
      }
    }
    // Choose one end speed for the axle and all its wet patches before
    // applying any of the impulses. A locked or driven axle keeps its speed.
    if (mode === 'free') {
      omega = (inertia * omega + coupledMomentum) / (inertia + coupledInertia);
    }
    let moment = 0, energy = 0;
    for (let i = 0; i < count; i++) {
      const { k, tx, ty, u, v, gain } = cells[i];
      const du = strokeChange(gain, tx * omega, u, norm);
      const dv = strokeChange(gain, ty * omega, v, norm);
      const ix = h[k] * du, iy = h[k] * dv;
      // A film needs the ordered additions before they round into the fields.
      record?.(k, ix, iy, tilt * ix, tilt * iy);
      mx[k] += ix;
      my[k] += iy;
      sx[k] += tilt * ix;
      sy[k] += tilt * iy;
      moment += tx * ix + ty * iy;
      energy += work(ix, u, norm, du) + work(iy, v, norm, dv);
    }
    load = area * moment / dt;
    shaft = mode === 'free' ? 0 : load;
    shaftWork += shaft * omega * dt;
    waterWork += area * energy;
    rotation += omega * dt;
    ticks++;
  }

  return {
    couple,
    sample,
    centres: () => place(rotation).map((c) => ({ ...c })),
    power(target = speed) {
      speed = drive(target);
      set('powered', speed);
    },
    reverse() {
      speed = -speed;
      set('powered', speed);
    },
    free: () => set('free', omega),
    lock: () => set('locked', 0),
    read: () => ({
      ticks,
      mode,
      omega,
      speed,
      angle: start + rotation,
      turns: rotation / turn,
      load,
      shaft,
      power: mode === 'powered' ? shaft * omega : 0,
      shaftWork,
      waterWork,
      switchWork,
      kinetic: 0.5 * inertia * omega * omega,
    }),
  };
}
