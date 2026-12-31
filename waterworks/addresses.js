// Exhaustive reference for two questions with integer addresses.
// Keep the samples in launch order and the full fixed-history response.
import { DX, NX, NY } from '../site/freeboard/fluid.js';
import { moving } from './experiment.js';
import { prepare, run } from './pool.js';
import { sources } from './source.js';
import { witness } from './witness.js';

// Record the launch indices on either side, plus the direction.
// Exactly on the cut is neutral. Loss invalidates the whole reading.
export function crossings(points) {
  if (points.includes(null)) {
    return null;
  }
  if (!points.every((p) => Number.isFinite(p.x))) {
    throw new RangeError('Invalid line coordinate');
  }
  const events = [];
  for (let face = 1; face < NX; face++) {
    let last = 0, from = -1;
    for (const [to, point] of points.entries()) {
      const side = Math.sign(point.x - face * DX);
      if (side !== 0) {
        if (side * last < 0) {
          events.push({ face, from, to, direction: side });
        }
        from = to;
        last = side;
      }
    }
  }
  return events;
}

export function fold(detach) {
  const line = witness({ x: 9.45, y: 3.20, radius: 0.4, samples: 512, line: 180 });
  const disk = { x: 9.82, y: 3.20, radius: 0.06 };
  const { checks } = moving({ disk, detach, witness: line });
  const points = line.positions().surface.line;
  return { points, events: crossings(points), at180: checks.at(-1).surface.line.crossings };
}

export function release(blockTicks) {
  const { water } = prepare();
  const options = { end: 78, crest: 1.46 };
  const select = ({ face }, time) => time === 0.65 && face >= 256 && face <= 258;
  let sweeps = 0;
  const faces = [];
  const trial = run(water, {
    ...options,
    afterSweep() {
      sweeps++;
    },
    afterExits(sends, time) {
      for (const send of sends) {
        if (select(send, time)) {
          faces.push(send.face);
        }
      }
    },
  });
  if (!trial.reached) {
    throw new Error('Incomplete release');
  }
  return { sweeps, faces, weights: sources(water, options, select, blockTicks) };
}

if (import.meta.main) {
  for (const detach of [false, true]) {
    const { points, events } = fold(detach);
    console.log(detach ? 'Detached' : 'Attached', points.length, 'samples on', NX - 1, 'cuts');
    console.log(events?.length, 'strict crossings. At cut 180', events?.filter((e) => e.face === 180));
  }
  const { weights, sweeps, faces } = release();
  console.log('Release over', sweeps, 'sweeps to faces', faces);
  for (const [index, name] of ['upper', 'lower'].entries()) {
    const layer = weights.subarray(index * NX * NY, (index + 1) * NX * NY);
    console.log(name, layer.filter((w) => w !== 0).length, 'nonzero responses of', layer.length);
  }
}
