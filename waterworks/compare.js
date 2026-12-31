// deno run waterworks/compare.js rotation
// node waterworks/refine.js 3 rotation
import { NX, NY, Pool } from '../site/freeboard/fluid.js';
import { deformation } from './deformation.js';
import { moving } from './experiment.js';
import { CornerPool, FittedPool, JointPool, JointSlabs } from './joint.js';
import { rotation } from './rotation.js';
import { witness } from './witness.js';
import { compareWalls } from './wall.js';
import { compareAdjustment } from './adjustment.js';

const scale = NX / 192;
const disks = {
  corner: { x: 9.85, y: 4.85 },
  overlap: { x: 8.95, y: 4.5 },
  paths: { x: 166 * 10 / 192, y: 20.5 * 10 / 192 },
};

// An 80 cm line and a separate small marked disk near its right tip.
// Both see the same water from tick 84. Only the disk has a dose.
export function hoopTrial(
  { Water = Pool, detach = false, skip = false, samples = 512, method = 'linear' } = {},
) {
  const disk = { x: 9.82, y: 3.20, radius: 0.06 };
  const small = witness({ ...disk, samples, line: 187 * scale });
  const wide = witness({ x: 9.45, y: 3.20, radius: 0.4, samples, line: 180 * scale });
  const pair = {
    afterSpill(pool, dt) {
      wide.afterSpill(pool, dt);
      small.afterSpill(pool, dt);
    },
    read(dye, escaped) {
      const { surface, upper } = wide.read();
      return {
        surfaceLine: surface.line,
        upperLine: upper.line,
        disk: small.read(dye, escaped),
      };
    },
  };
  return moving({ Water, disk, detach, skip, method, witness: pair });
}

function report(name, result) {
  console.log(JSON.stringify({ name, NX, NY, ...result }));
}

export function compare(name) {
  if (name === 'wall') {
    compareWalls();
  } else if (name === 'adjustment') {
    compareAdjustment();
  } else if (name === 'rotation') {
    const hz = 240 * scale;
    for (const prescribed of [true, false]) {
      const waters = prescribed ? [Pool, JointPool] : [Pool, JointPool, JointSlabs, FittedPool, CornerPool];
      for (const Water of waters) {
        for (const degrees of [0, 22.5, 45]) {
          const trial = rotation(degrees, { Water, prescribed, hz });
          report(name, { water: Water.name, hz, prescribed, degrees, ...trial });
        }
      }
    }
  } else if (name === 'fold') {
    for (const [method, { turn, returned }] of Object.entries(deformation('fold'))) {
      report(name, { method, turn, returned });
    }
  } else if (name === 'hoop') {
    for (const Water of [Pool, JointPool, FittedPool, CornerPool]) {
      for (const detach of [false, true]) {
        for (const method of Water === Pool && !detach ? ['donor', 'linear'] : ['linear']) {
          const { checks } = hoopTrial({ Water, detach, method });
          report(name, { water: Water.name, detach, method, ...checks.at(-1) });
        }
      }
    }
  } else if (name === 'cut') {
    for (const Water of [Pool, JointPool, FittedPool]) {
      for (const skip of [false, true]) {
        const { pool } = moving({ Water, skip, disk: null });
        report(name, { water: Water.name, skip, litres: 1000 * pool.escaped });
      }
    }
  } else if (Object.hasOwn(disks, name)) {
    const disk = disks[name];
    // Use the same physical section even on finer grids.
    const line = scale * Math.round(disk.x * 192 / 10);
    for (const Water of [Pool, JointPool, FittedPool]) {
      for (const method of ['donor', 'linear']) {
        const w = witness({ ...disk, line });
        const { checks, pool } = moving({ Water, method, disk, witness: w });
        report(name, {
          water: Water.name,
          method,
          disk,
          line,
          litres: 1000 * pool.escaped,
          ...checks.at(-1),
        });
      }
    }
  } else {
    throw new Error('Choose wall, adjustment, rotation, fold, hoop, cut, corner, overlap or paths');
  }
}

if (import.meta.main) {
  compare(Deno.args[0] ?? 'rotation');
}
