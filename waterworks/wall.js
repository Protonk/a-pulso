// First transport substep on a sealed pool. x runs right, y runs near.
// All moments are rates of ∫(x my − y mx) dA about the centre, m⁵/s².
import { DT, DX, G, NX, NY, Pool } from '../site/freeboard/fluid.js';
import { waveSpeed } from '../site/motion.js';
import { CornerPool, covariance, FittedPool, JointPool } from './joint.js';
import { edge as edgeMoment } from './torque.js';

const profiles = ['slip', 'shear', 'pressure', 'normal'];
const dt = DT / (4 * (NX / 192));

export function seed(pool, profile = 'slip') {
  if (!profiles.includes(profile)) {
    throw new RangeError('Unknown wall profile');
  }
  const { h, mx, my, sx, sy } = pool;
  for (let k = 0; k < NX * NY; k++) {
    const x = (k % NX + 0.5) / NX, y = (Math.floor(k / NX) + 0.5) / NY;
    // Smooth slip in both halves. Tangential gradients give a donor torque.
    mx[k] = profile === 'slip' ? 0.35 * Math.sin(Math.PI * x) * (1 + 0.3 * Math.cos(Math.PI * y)) : 0;
    my[k] = profile === 'slip' ? 0.45 * Math.sin(Math.PI * y) * (1 - 0.2 * Math.cos(Math.PI * x)) : 0;
    // A zero mean can hide opposed flows into and away from the x walls.
    sx[k] = profile === 'shear' ? 0.35 : 0;
    sy[k] = profile === 'shear' ? 0.45 * Math.sin(Math.PI * y) : 0;
    // Isolate two wall moments with the same bilinear variation, first
    // in pressure at rest and then in fitted normal stress at unit depth.
    h[k] = 1;
    if (profile === 'pressure' || profile === 'normal') {
      const a = Math.sqrt(1 + 0.08 * (2 * x - 1) * (2 * y - 1));
      if (profile === 'pressure') {
        h[k] = a;
      } else {
        sx[k] = 0.35 * a;
      }
    }
  }
  return pool;
}

const x = (k) => (k % NX + 0.5 - NX / 2) * DX;
const y = (k) => (Math.floor(k / NX) + 0.5 - NY / 2) * DX;

export function moments({ h, mx, my, sx, sy }) {
  let pressure = 0, normal = 0, reflection = 0;
  function edge(k, alongX, sign) {
    const arm = alongX ? y(k) : -x(k);
    const m = alongX ? mx[k] : my[k], s = alongX ? sx[k] : sy[k];
    // In the mirrored normal flux the two quadratic stresses agree.
    // The velocity jump gives sign * speed * m, so the sign appears
    // twice in its moment and drops out. Keep that numerical term separate.
    pressure += DX * arm * sign * G * h[k] ** 2 / 2;
    normal += DX * arm * sign * Pool.normalStress(h[k], m, s).mean;
    reflection += DX * arm * waveSpeed(G, h[k], m / h[k], s / h[k]) * m;

    // The mirror carries no tangent stress. Summing the internal face
    // averages in x minus y leaves just half of two opposing strips.
    // A corner belongs to both sums and cancels.
    return covariance(h[k], mx[k], my[k], sx[k], sy[k]).mean;
  }
  let left = 0, right = 0, top = 0, bottom = 0;
  for (let k = 0; k < NX * NY; k += NX) {
    left += edge(k, true, -1);
    right += edge(k + NX - 1, true, 1);
  }
  for (let k = 0; k < NX; k++) {
    top += edge(k, false, -1);
    bottom += edge(k + NX * (NY - 1), false, 1);
  }
  return {
    pressure,
    normal,
    reflection,
    wall: pressure + normal + reflection,
    covariance: DX ** 2 * edgeMoment(left, right, top, bottom),
  };
}

// Reconstruct the two signed half-column donors from the accepted water
// fluxes. Each internal normal impulse pair has zero net moment.
export function carried({ h, mx, my, sx, sy }, record) {
  function face({ mass, contrast }, k, stride, m, s) {
    const upper = mass[k] + contrast[k], lower = mass[k] - contrast[k];
    const a = upper > 0 ? k : k + stride, b = lower > 0 ? k : k + stride;
    return (upper * (m[a] + s[a]) / h[a] + lower * (m[b] - s[b]) / h[b]) / 2;
  }
  let sum = 0;
  for (let k = 0; k < NX * NY; k++) {
    if (k % NX !== NX - 1) {
      sum += face(record.x, k, 1, my, sy);
    }
    if (k < NX * (NY - 1)) {
      sum -= face(record.y, k, NX, mx, sx);
    }
  }
  return DX ** 2 * sum;
}

export function wall(profile = 'slip') {
  const before = seed(new Pool(Infinity, dt), profile);
  const terms = moments(before);
  let donor, edgeShearRate;
  function rate(Water) {
    const pool = seed(new Water(Infinity, dt), profile);
    let sum = 0;
    pool.step({
      joint(record) {
        if (record.dt !== dt) {
          throw new Error('Expected one wall substep');
        }
        if (Water === JointPool) {
          donor = carried(before, record);
          // A local check of the reflected normal shear at the left wall,
          // after exchange and before viscosity. Units m²/s².
          const k = NX * (NY / 2);
          edgeShearRate = (pool.sx[k] - before.sx[k]) / dt;
        }
        for (let k = 0; k < NX * NY; k++) {
          sum += x(k) * (pool.my[k] - before.my[k]) - y(k) * (pool.mx[k] - before.mx[k]);
        }
      },
    });
    return DX ** 2 / dt * sum;
  }
  const joint = rate(JointPool), fitted = rate(FittedPool), corner = rate(CornerPool);
  const error = Math.max(
    Math.abs(joint - terms.wall - donor),
    Math.abs(fitted - terms.wall - donor - terms.covariance),
    Math.abs(corner - terms.wall - donor),
  );
  return { profile, dx: DX, dt, ...terms, donor, joint, fitted, corner, error, edgeShearRate };
}

export function compareWalls() {
  for (const profile of profiles) {
    console.log(JSON.stringify(wall(profile)));
  }
}

if (import.meta.main) {
  compareWalls();
}
