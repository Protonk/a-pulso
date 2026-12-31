// Exact rational control for one passive release. Every chronological
// stage contributes a denominator 2^1074, enough even for subnormals.
import { DX, NX, NY } from '../../site/freeboard/fluid.js';

const cells = NX * NY;
const unit = 1n << 1074n;

function units(x) {
  if (!(Math.abs(x) <= 1)) {
    throw new RangeError('Expected a finite fraction');
  }
  // Split the shift so the floating product cannot overflow.
  const scaled = x * 2 ** 1023;
  return Number.isInteger(scaled) ? BigInt(scaled) << 51n : BigInt(scaled * 2 ** 51);
}

// Pull each positive target back to every possible donor, keeping
// the exact integer numerator at each order.
function pull(targets, donorsOf) {
  const sources = new Map();
  for (const [target, coefficients] of targets) {
    const give = (address, fraction, change = 0) => {
      if (fraction === 0n) {
        return;
      }
      if (fraction < 0n || address < 0 || address >= 2 * cells) {
        throw new Error('Invalid donor or overspent fraction');
      }
      let row = sources.get(address);
      if (!row) {
        row = new Map();
        sources.set(address, row);
      }
      for (const [order, amount] of coefficients) {
        const next = order + change;
        row.set(next, (row.get(next) ?? 0n) + amount * fraction);
      }
    };
    donorsOf(target, give);
  }
  return sources;
}

export function fractions(steps) {
  if (steps.length !== 17 || !steps[16].exits || steps.slice(0, 16).some((s) => s.exits)) {
    throw new RangeError('Use the fixed sixteen sweeps and one final discharge');
  }
  let table = new Map();
  for (const { cell, selected, depth } of steps[16].exits) {
    const fraction = units(selected / (depth * (DX * DX) / 2));
    if (fraction > 0n) {
      table.set(cell, new Map([[0, fraction]]));
    }
  }
  for (let j = 15; j >= 0; j--) {
    const { exchange, face, stride } = steps[j];
    table = pull(table, (i, give) => {
      const e = i < cells ? exchange[i] : -exchange[i - cells];
      give(i, unit - units(Math.max(0, e)));
      give(i < cells ? i + cells : i - cells, units(Math.max(0, -e)), 1);
    });
    table = pull(table, (i, give) => {
      const left = face[i - stride] ?? 0, right = face[i];
      give(i, unit - units(Math.max(0, -left)) - units(Math.max(0, right)));
      give(i - stride, units(Math.max(0, left)));
      give(i + stride, units(Math.max(0, -right)));
    });
  }
  return { table, denominator: unit ** 33n };
}

// Check every zero as well as every positive term. Report the smallest
// whole multiple of 2^-52 bounding the relative error of this run.
export function compareTerms({ table, denominator }, fields) {
  if (fields.length !== 17 || fields.some((a) => a.length !== 2 * cells)) {
    throw new RangeError('Expected seventeen full coefficient fields');
  }
  const counts = new Array(17).fill(0);
  const scale = denominator / unit;
  let worst = 0n;
  for (const [order, field] of fields.entries()) {
    for (let i = 0; i < field.length; i++) {
      const amount = table.get(i)?.get(order) ?? 0n;
      const x = field[i];
      if (!(amount === 0n ? x === 0 : x > 0)) {
        throw new Error(`Support changed at order ${order}, address ${i}`);
      }
      if (amount !== 0n) {
        counts[order]++;
        const delta = units(x) * scale - amount;
        const scaled = (delta < 0n ? -delta : delta) << 52n;
        const error = (scaled + amount - 1n) / amount;
        if (error > worst) {
          worst = error;
        }
      }
    }
  }
  return { counts, relativeEpsilons: Number(worst) };
}
