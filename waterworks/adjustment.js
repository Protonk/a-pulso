// Follow the first wall test to a common time of 1/12 s. Run with
// deno run waterworks/adjustment.js or refine the grid at odd scales.
import { DX, G, NX, NY, Pool } from '../site/freeboard/fluid.js';
import { waveSpeed } from '../site/motion.js';
import { CornerPool, FittedPool, JointPool } from './joint.js';
import { carried, moments, seed } from './wall.js';

const scale = NX / 192;
const profiles = ['shear', 'pressure'];
const waters = [JointPool, FittedPool, CornerPool];

// Cell-centre angular momentum per unit density, m⁵/s.
function angular({ mx, my }) {
  let sum = 0;
  for (let k = 0; k < NX * NY; k++) {
    sum += (k % NX + 0.5 - NX / 2) * my[k] - (Math.floor(k / NX) + 0.5 - NY / 2) * mx[k];
  }
  return DX ** 3 * sum;
}

// Inward force per unit width and density at a left mirror, m³/s².
function force(h, m, s) {
  const speed = waveSpeed(G, h, m / h, s / h);
  return G * h ** 2 / 2 + Pool.normalStress(h, m, s).mean - speed * m;
}

export function adjustment(profile = 'shear', Water = JointPool) {
  if (!profiles.includes(profile) || !waters.includes(Water) || scale % 2 !== 1 || NY !== scale * 96) {
    throw new RangeError('Use a wall control, a supported water model and an odd refinement');
  }
  const ticks = 40 * scale, dt = 1 / (480 * scale);
  const pool = seed(new Water(Infinity, dt), profile);
  // Both probes lie on the same physical row. One follows the first
  // column, the other keeps the original centre (x = 5/192 m).
  const offset = (scale - 1) / 2;
  const edge = NX * (NY / 2 + offset), fixed = edge + offset;
  const fields = ['mx', 'my', 'sx', 'sy'];
  const before = Object.fromEntries(fields.map((key) => [key, new Float64Array(NX * NY)]));
  const impulse = { pressure: 0, normal: 0, reflection: 0, donor: 0, covariance: 0, mix: 0 };
  const initial = angular(pool);
  let firstRate, edgeRate, fixedRate;
  for (let t = 0; t < ticks; t++) {
    const wall = moments(pool);
    impulse.pressure += dt * wall.pressure;
    impulse.normal += dt * wall.normal;
    impulse.reflection += dt * wall.reflection;
    // The shared vertex correction has zero total moment on every step.
    if (Water === FittedPool) {
      impulse.covariance += dt * wall.covariance;
    }
    for (const key of fields) {
      before[key].set(pool[key]);
    }
    let transported;
    pool.step({
      joint(record) {
        if (record.dt !== dt) {
          throw new Error('Expected one accepted step per tick');
        }
        impulse.donor += dt * carried({ h: record.h, ...before }, record);
        transported = angular(pool);
        // Transport and exchange only. Shear momentum rates in m²/s².
        edgeRate = (pool.sx[edge] - before.sx[edge]) / dt;
        fixedRate = (pool.sx[fixed] - before.sx[fixed]) / dt;
        if (t === 0) {
          firstRate = edgeRate;
        }
      },
    });
    impulse.mix += angular(pool) - transported;
  }
  const change = angular(pool) - initial;
  const error = Math.abs(change - Object.values(impulse).reduce((a, b) => a + b));
  return {
    profile,
    water: Water.name,
    dx: DX,
    dt,
    ticks,
    firstRate,
    edgeRate,
    fixedRate,
    edgeShear: pool.sx[edge],
    fixedShear: pool.sx[fixed],
    // Evaluate the instantaneous wall terms on the final mixed water.
    edgeForce: force(pool.h[edge], pool.mx[edge], pool.sx[edge]),
    finalWall: moments(pool).wall,
    impulse,
    change,
    error,
  };
}

export function compareAdjustment() {
  for (const profile of profiles) {
    for (const Water of waters) {
      console.log(JSON.stringify(adjustment(profile, Water)));
    }
  }
}

if (import.meta.main) {
  compareAdjustment();
}
