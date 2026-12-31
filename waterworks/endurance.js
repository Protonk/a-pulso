// Opt-in stress trial. Run with deno run waterworks/endurance.js.
// Eight alternating quarter-second strokes, each followed by a hold of
// equal duration. The powered hoop reverses once a second. Both contacts
// respond to their own water, sharing the same commands across solvers.
import { Hand, Pool } from '../site/freeboard/fluid.js';
import { makeHoop } from '../site/freeboard/hoop.js';
import { CornerPool, FittedPool, JointPool } from './joint.js';

const seconds = 4;

function strokes() {
  const hand = new Hand();
  hand.feed(0, 6.8, 1.8, true);
  for (let i = 0; i < 2 * seconds; i++) {
    const point = i % 2 ? [6.8, 1.8] : [9.5, 4.5];
    hand.feed(i / 2 + 0.25, ...point);
    hand.feed(i / 2 + 0.5, ...point);
  }
  return hand;
}

// Volume errors in m³, depths in m. Energy and work use the pool's
// half-column convention per unit density. Check contact work before
// transport, discharge or damping has a chance to change the energy.
// Sample depths, energy and volume balance after each accepted substep.
export function endurance(Model, contactHz = 120, waterHz = contactHz) {
  const subdivisions = waterHz / contactHz;
  if (
    !Number.isSafeInteger(contactHz) || contactHz < 120 || contactHz % 4 !== 0 ||
    !Number.isSafeInteger(waterHz) || !Number.isInteger(subdivisions) || subdivisions < 1
  ) {
    throw new RangeError(
      'Choose a contact rate divisible by four and a whole number of water ticks per visit',
    );
  }
  const pool = new Model(undefined, 1 / waterHz);
  const hand = strokes(), hoop = makeHoop({ x: 7.9, y: 2.9, speed: 1.8 });
  const { h, mx, my, sx, sy } = pool;
  const contact = { h, mx, my, sx, sy, tickSeconds: 1 / contactHz };
  const initial = pool.inspect().mass;
  let energy = 0, peakEnergy = 0, work = 0, maxWorkError = 0;
  let steps = 0, maxCfl = 0, low = Infinity, high = 0, maxResidual = 0;
  let previous = 0, minStrokeImpulse = Infinity;
  const observer = {
    afterMix(p) {
      steps++;
      const state = p.inspect();
      energy = state.energy;
      peakEnergy = Math.max(energy, peakEnergy);
      low = Math.min(low, state.low);
      high = Math.max(high, state.high);
      maxCfl = Math.max(maxCfl, state.cfl);
      maxResidual = Math.max(maxResidual, Math.abs(state.mass + state.escaped - initial));
      if (
        !(low > 0 && Number.isFinite(energy) && maxResidual < 1e-9 &&
          maxCfl <= 0.76 + 1e-14)
      ) {
        throw new Error(`${Model.name} water check failed at accepted step ${steps}`);
      }
    },
  };

  const start = performance.now();
  for (let tick = 0; tick < seconds * contactHz; tick++) {
    if (tick && tick % contactHz === 0) {
      hoop.reverse();
    }
    hoop.couple(contact);
    hand.apply(contact, tick * contact.tickSeconds + contact.tickSeconds);
    const next = hand.work + hoop.read().waterWork;
    const gain = pool.inspect().energy - energy;
    maxWorkError = Math.max(maxWorkError, Math.abs(gain - (next - work)));
    work = next;
    if ((tick + 1) % (contactHz / 2) === 0) {
      minStrokeImpulse = Math.min(minStrokeImpulse, hand.totalImpulse - previous);
      previous = hand.totalImpulse;
    }
    for (let j = 0; j < subdivisions; j++) {
      pool.step(observer);
    }
  }
  const runtimeMs = performance.now() - start;
  if (!(maxWorkError < 1e-9 && minStrokeImpulse > 0 && hoop.read().ticks === seconds * contactHz)) {
    throw new Error(`${Model.name} contact check failed`);
  }
  return {
    solver: Model.name,
    seconds,
    contactHz,
    waterHz,
    steps,
    maxCfl,
    low,
    high,
    litres: pool.escaped * 1000,
    maxResidual,
    energy,
    peakEnergy,
    handWork: hand.work,
    hoopWork: hoop.read().waterWork,
    maxWorkError,
    minStrokeImpulse,
    runtimeMs,
  };
}

if (import.meta.main) {
  // Refine the water clock first, then the contact clock alone.
  for (const [contactHz, waterHz] of [[120, 120], [120, 480], [240, 480]]) {
    for (const Model of [Pool, JointPool, FittedPool, CornerPool]) {
      console.log(JSON.stringify(endurance(Model, contactHz, waterHz)));
    }
  }
}
