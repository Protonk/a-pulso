// Fixed passive release from addresses.js. Capture the actual signed
// fractions while the Freeboard sweep buffers still belong to this step.
import { prepare, run } from '../pool.js';
import { captureExits, captureSweep } from '../source.js';

export function firstSpill() {
  const launch = prepare();
  if (!launch.reached || launch.water.tick !== 72) {
    throw new Error('Missing tick 72 release');
  }
  const steps = [];
  const trial = run(launch.water, {
    end: 78,
    crest: 1.46,
    afterSweep(s) {
      steps.push(captureSweep(s));
    },
    afterExits(sends, time) {
      if (!sends.length) {
        return;
      }
      const faces = sends.map((s) => s.face);
      if (steps.length !== 16 || time !== 0.65 || faces.join(',') !== '256,257,258') {
        throw new Error('First spill changed, check the preparation and solver');
      }
      steps.push(captureExits(sends, time, () => true));
    },
  });
  if (!trial.reached || steps.length !== 17 || !steps.at(-1).exits) {
    throw new Error('Missing final discharge');
  }
  return steps;
}
