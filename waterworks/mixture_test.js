import assert from 'node:assert/strict';
import { DT, DX, firstLane, NX, NY, Pool, rimCell } from '../site/freeboard/fluid.js';
import { discharge, transport } from './dye.js';
import { JointPool } from './joint.js';
import { jointTransport } from './joint_dye.js';
import { capture } from './pool.js';
import { reconstruct } from './reconstruct.js';
import { sources } from './source.js';
import { observeSweeps } from './transfers.js';

const lane = NY / 2, wall = lane * NX + NX - 1, face = firstLane(1) + lane;
const near = (x, y) => assert.ok(Math.abs(x - y) < 1e-14, `${x} vs ${y}`);

function dose(a, b) {
  const dye = new Float64Array(2 * NX * NY);
  dye[wall - 1] = a;
  dye[wall] = b;
  return dye;
}

// One accepted step on level water. A fraction f = 0.1 enters the wall
// cell from its neighbour. Each dose alone has zero slope in that donor.
// Together their last three masses are 0, 1, 2 mg. The limited slope is
// one, so the departing strip gains f(1-f)/2 mg, exactly 0.045 mg.
for (const Model of [Pool, JointPool]) {
  Deno.test(`${Model.name} source weights add for donor transport and fail for a limited mixture`, () => {
    const pool = new Model(1, DT / 2);
    pool.h.fill(1);
    pool.mx.fill(1.25);
    const water = capture(pool);
    const donor = [dose(1, 0), dose(0, 2), dose(1, 2)];
    const limited = donor.map((d) => d.slice());
    const scratch = dose(0, 0), sends = [];
    pool.out = (side, lane, volume) => {
      const cell = rimCell(side, lane);
      sends.push({ face: firstLane(side) + lane, cell, depth: pool.h[cell], volume });
    };

    // All six tracers read exactly the same live water transfers.
    const observer = Model === Pool
      ? observeSweeps((s) => {
        for (const d of donor) {
          transport(d, s, scratch);
        }
        for (const d of limited) {
          reconstruct(d, s, scratch);
        }
      })
      : {
        joint(s) {
          for (const d of donor) {
            jointTransport(d, s, scratch);
          }
          for (const d of limited) {
            jointTransport(d, s, scratch, true);
          }
        },
      };
    pool.step(observer);
    assert.equal(pool.dt, DT / 2);
    const index = sends.findIndex((s) => s.face === face);
    const { depth, volume } = sends[index];
    near(depth, 1.1);
    near(donor[2][wall], 2.1);
    near(limited[2][wall], 2.145);
    const fraction = volume / (depth * DX * DX / 2);
    const cup = (d) => discharge(d, sends).recovered[index];
    const [a, b, together] = donor.map(cup);
    const [first, second, mixed] = limited.map(cup);
    near(a, 0.1 * fraction);
    near(b, 2 * fraction);
    near(first, a);
    near(second, b);
    near(together, a + b);
    near(mixed - (first + second), 0.045 * fraction);
    assert.ok(mixed > together);
    near(limited[2].reduce((sum, mg) => sum + mg, 0) + mixed, 3);
    if (Model === Pool) {
      const weights = sources(water, { end: 1, crest: 1 }, (s) => s.face === face);
      near(weights[wall - 1] + 2 * weights[wall], together);
    }
  });
}
