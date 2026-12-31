// One dilute tracer in a bare pool. Each invocation owns its masses.
// In a fixed experiment, a second colour can use the same dated settings.
import { DX, firstLane, lengthOf, NX, NY, rimCell } from '../site/freeboard/fluid.js';
import { run } from './pool.js';
import { checkCurtain, curtain } from './transfers.js';
import { doseAt } from './dose.js';
import { discharge, transport } from './dye.js';

const cells = NX * NY;
const litres = DX * DX * 500;

function sensor(gate) {
  if (
    !Number.isInteger(gate.face) || gate.face < 0 || gate.face >= 2 * (NX + NY) ||
    !Number.isFinite(gate.above) || gate.above < 0 || !Number.isFinite(gate.open) || gate.open < 0
  ) {
    throw new RangeError('Expected a rim face, a concentration in mg/L and an open height');
  }
  for (let side = 0; side < 4; side++) {
    const lane = gate.face - firstLane(side);
    if (lane < lengthOf(side)) {
      return rimCell(side, lane);
    }
  }
}

function inventory(dye) {
  let amount = 0, correction = 0;
  for (const mass of dye) {
    if (!(Number.isFinite(mass) && mass >= 0)) {
      throw new RangeError('Expected finite nonnegative dye masses');
    }
    const add = mass - correction;
    const next = amount + add;
    correction = next - amount - add;
    amount = next;
  }
  return amount;
}

export function contrast(water, {
  initial,
  doses = [],
  gate,
  nextCrest,
  curtain: line,
  ...options
}) {
  if (initial !== undefined && (!(initial instanceof Float64Array) || initial.length !== 2 * cells)) {
    throw new RangeError('Expected initial upper and lower masses in mg');
  }
  const dye = initial ? initial.slice() : new Float64Array(2 * cells);
  const scratch = new Float64Array(dye.length);
  const sources = doses.map((d) => doseAt(d, options.hz ?? water.hz));
  const balance = { initial: inventory(dye), offered: 0, delivered: 0, escaped: 0 };
  const mixing = { horizontal: 0, exchange: 0, refill: 0 };
  const readings = [];
  if ((gate && options.settings) || (nextCrest !== undefined && !gate)) {
    throw new RangeError('Choose a live gate or recorded settings');
  }
  const detector = gate ? sensor(gate) : null;
  if (line) {
    checkCurtain(line);
  }
  const closed = options.crest ?? Infinity;
  if (nextCrest !== undefined && nextCrest !== closed && nextCrest !== gate.open) {
    throw new RangeError('The pending decision must be a setting of this gate');
  }
  let next = nextCrest ?? closed;
  let crossing, setting, concentration;
  const result = run(water, {
    ...options,
    beforeTick(tick) {
      for (const apply of sources) {
        const { offered, delivered } = apply(dye, tick);
        balance.offered += offered;
        balance.delivered += delivered;
      }
    },
    afterSweep(s) {
      if (line) {
        crossing = curtain(s, line, dye) ?? crossing;
      }
      const loss = transport(dye, s, scratch);
      mixing.horizontal += loss.horizontal;
      mixing.exchange += loss.exchange;
    },
    beforeSpill(_time, rim, crest) {
      setting = crest;
      if (gate) {
        // The previous reading controls this discharge. Take the next
        // reading before the upper layer empties and refills.
        setting = next;
        concentration = dye[detector] / (litres * rim[gate.face]);
        next = concentration > gate.above ? gate.open : closed;
      }
      return setting;
    },
    afterExits(sends, time) {
      const { recovered, refill } = discharge(dye, sends);
      mixing.refill += refill;
      for (let i = 0; i < sends.length; i++) {
        balance.escaped += recovered[i];
        sends[i].mg = recovered[i];
      }
      readings.push({ time, crest: setting, concentration, crossing, sends });
      crossing = undefined;
    },
  });
  balance.remaining = inventory(dye);
  balance.retained = balance.offered - balance.delivered;
  balance.residual = balance.initial + balance.delivered - balance.escaped - balance.remaining;
  const scale = balance.initial + balance.delivered;
  if (
    ![...Object.values(balance), ...Object.values(mixing), scale].every(Number.isFinite) ||
    Math.abs(balance.residual) > scale * 1e-10
  ) {
    throw new Error('Unbalanced dye inventory');
  }
  return { ...result, dye, balance, mixing, readings, nextCrest: gate ? next : undefined };
}
