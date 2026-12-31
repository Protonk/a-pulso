// Excursion uses the ordinary Freeboard grid, bed and solver. A cut is at
// the start of a tick, before either contact. Only the water continues.
import { DT, firstLane, lengthOf, NX, NY, Pool, rimCell } from '../site/freeboard/fluid.js';
import { makeHoop } from '../site/freeboard/hoop.js';
import { observeSweeps } from './transfers.js';

const names = ['h', 'mx', 'my', 'sx', 'sy'];
const cells = NX * NY;
const wall = [];
for (let side = 0; side < 4; side++) {
  for (let lane = 0; lane < lengthOf(side); lane++) {
    wall[firstLane(side) + lane] = rimCell(side, lane);
  }
}

function count(value) {
  return Number.isSafeInteger(value) && value >= 0;
}

function checkClock(tick, hz, xFirst) {
  if (!count(tick) || !count(hz) || hz < 1 / DT || typeof xFirst !== 'boolean') {
    throw new RangeError('Expected a tick, a rate of at least 120 Hz and a sweep order');
  }
}

function checkWater({ tick, hz, xFirst, escaped, fields }) {
  checkClock(tick, hz, xFirst);
  if (!Number.isFinite(escaped) || escaped < 0) {
    throw new RangeError('Invalid escaped volume');
  }
  if (!(fields instanceof Float64Array) || fields.length !== names.length * cells) {
    throw new RangeError('Expected five binary64 fields on the Freeboard grid');
  }
  for (let i = 0; i < fields.length; i++) {
    if (!Number.isFinite(fields[i]) || (i < cells && fields[i] <= 0)) {
      throw new RangeError('Water needs finite fields and positive depths');
    }
  }
}

function inventory(pool) {
  const { mass, energy, escaped } = pool.inspect();
  if (!Number.isFinite(mass + escaped) || !Number.isFinite(energy)) {
    throw new RangeError('Nonfinite pool inventory');
  }
  return mass + escaped;
}

function save(pool, tick, hz, initial) {
  const total = inventory(pool);
  if (initial !== undefined && Math.abs(total - initial) > 1e-11 * Math.max(1, initial)) {
    throw new Error('Pool volume plus escaped volume changed');
  }
  const fields = new Float64Array(names.length * cells);
  names.forEach((name, i) => fields.set(pool[name], i * cells));
  const water = { tick, hz, xFirst: pool.tick % 2 === 1, escaped: pool.escaped, fields };
  checkWater(water);
  return water;
}

// Call between ticks. Keep the next sweep and cumulative loss, leaving
// the original pool and its contacts available to continue separately.
export function capture(pool) {
  const hz = Math.round(1 / pool.tickSeconds);
  if (1 / hz !== pool.tickSeconds) {
    throw new RangeError('The pool clock must have an integer rate in Hz');
  }
  return save(pool, pool.tick, hz);
}

// Moving trial in examples/freeboard/outlet.mjs. The hoop acts before the
// hand. The command to free its axle belongs to the start of tick 90.
export function prepare({ tick = 72, budget = tick } = {}) {
  if (!count(tick) || !count(budget)) {
    throw new RangeError('Expected nonnegative whole ticks');
  }
  const pool = new Pool();
  const initial = inventory(pool);
  const hoop = makeHoop({ x: 7.9, y: 2.9, inertia: 1.6 });
  pool.hand.feed(0, 6.8, 1.8, true);
  pool.hand.feed(0.45, 9.5, 4.5);
  pool.hand.feed(0.7, 9.5, 4.5, true);
  pool.hand.feed(0.95, 8.1, 4.7);
  while (pool.tick < Math.min(tick, budget)) {
    if (pool.tick === 90) {
      hoop.free();
    }
    if (pool.tick >= 60) {
      hoop.couple(pool);
    }
    pool.step();
  }
  return { water: save(pool, pool.tick, 1 / DT, initial), reached: pool.tick === tick };
}

// A replay fixes the settings seen at the outlet, never the volumes sent.
// An edit may change the step lengths, so use dates rather than step indices.
function checkCrest(crest) {
  if (crest !== Infinity && (!Number.isFinite(crest) || crest < 0)) {
    throw new RangeError('Expected a nonnegative rim height or Infinity');
  }
}

export function run(water, {
  start = water.tick,
  hz = water.hz,
  xFirst = water.xFirst,
  end,
  budget = end - start,
  crest = Infinity,
  settings = [],
  beforeTick,
  afterSweep,
  beforeSpill,
  afterExits,
}) {
  checkWater(water);
  checkClock(start, hz, xFirst);
  if (!count(end) || end < start || !count(budget)) {
    throw new RangeError('Expected a deadline at or after the start and a whole tick budget');
  }
  checkCrest(crest);
  let previous = -Infinity;
  for (const setting of settings) {
    if (!Number.isFinite(setting.time) || setting.time < 0 || setting.time <= previous) {
      throw new RangeError('Rim settings need increasing dates');
    }
    previous = setting.time;
    checkCrest(setting.crest);
  }
  const stop = start + Math.min(end - start, budget);
  if (stop < end && stop / hz >= end / hz) {
    throw new RangeError('The water clock cannot distinguish the deadline');
  }

  // With an empty hand and no hoop, internal tick parity selects the
  // sweep order independently of the dates on the experiment clock.
  const pool = new Pool(crest, 1 / hz);
  pool.tick = xFirst ? 1 : 0;
  pool.escaped = water.escaped;
  names.forEach((name, i) => pool[name].set(water.fields.subarray(i * cells, (i + 1) * cells)));
  const initial = inventory(pool);
  const steps = [];
  const sweeps = afterSweep ? observeSweeps(afterSweep) : null;
  let nextSetting = 0;
  let exits = [];
  pool.out = (side, lane, volume) => {
    if (!Number.isFinite(volume) || volume <= 0) {
      throw new RangeError('Expected a finite positive outlet volume');
    }
    const face = firstLane(side) + lane;
    steps.at(-1).sends.push({ face, volume });
    if (afterExits) {
      const cell = wall[face];
      exits.push({ face, cell, volume, depth: pool.h[cell] });
    }
  };
  for (let tick = start; tick < stop; tick++) {
    beforeTick?.(tick);
    let elapsed = 0, remaining = pool.tickSeconds;
    pool.step({
      ...sweeps,
      afterTransport(p, dt) {
        // Add small accepted steps directly. Follow the solver's remaining
        // time separately to anchor the last pair to the next tick date.
        elapsed += dt;
        const next = remaining - dt;
        const time = next === 0 ? (tick + 1) / hz : tick / hz + elapsed;
        if (!(next < remaining && time > (steps.at(-1)?.time ?? start / hz))) {
          throw new RangeError('The water clock stopped advancing');
        }
        remaining = next;
        const rim = Float64Array.from(wall, (k) => p.h[k]);
        steps.push({ time, dt, rim, sends: [] });
        while (nextSetting < settings.length && settings[nextSetting].time <= time) {
          p.crest = settings[nextSetting++].crest;
        }
        if (beforeSpill) {
          p.crest = beforeSpill(time, rim, p.crest);
          checkCrest(p.crest);
        }
      },
      afterSpill() {
        if (afterExits) {
          afterExits(exits, steps.at(-1).time);
          exits = [];
        }
      },
    });
  }
  return { water: save(pool, stop, hz, initial), reached: stop === end, steps };
}
