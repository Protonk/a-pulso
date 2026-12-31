import { DT, DX, Pool } from '../freeboard/fluid.js';
import { makeHoop } from '../freeboard/hoop.js';

const area = DX * DX, length = 180;
const fields = ['h', 'mx', 'my', 'sx', 'sy'];

// Kinetic energy change per unit density at the receiving cell. Evaluate
// this before each addition, including repeated visits during one push.
function work(p, [k, mx, my, sx, sy]) {
  const mean = (p.mx[k] + mx / 2) * mx + (p.my[k] + my / 2) * my;
  const shear = (p.sx[k] + sx / 2) * sx + (p.sy[k] + sy / 2) * sy;
  return area * (mean + shear) / p.h[k];
}

export function applyPush(pool, push) {
  let change = 0;
  for (const cell of push.cells) {
    const [k, mx, my, sx, sy] = cell;
    change += work(pool, cell);
    pool.mx[k] += mx;
    pool.my[k] += my;
    pool.sx[k] += sx;
    pool.sy[k] += sy;
  }
  return change;
}

// Only instrument the private hand used to make this film. The path
// identifies the contact slot. A refused charge earns no entry.
export function observeHand(hand, emit) {
  let contact;
  for (const [slot, path] of hand.paths.entries()) {
    const follow = path.apply.bind(path);
    path.apply = (pool, time, h) => {
      contact = slot === 0 ? 'hand' : 'hand2';
      follow(pool, time, h);
    };
  }
  const charge = hand.charge.bind(hand);
  hand.charge = (pool, k, nx, ny, v, norm, dv) => {
    const d = pool.h[k] * dv;
    const cell = [k, d * nx, d * ny, hand.tilt * d * nx, hand.tilt * d * ny];
    const change = work(pool, cell);
    if (!charge(pool, k, nx, ny, v, norm, dv)) {
      return false;
    }
    emit(contact, cell, change);
    return true;
  };
}

function gesture(hand, skip) {
  hand.feed(0, 6.8, 1.8, true);
  hand.feed(0.45, 9.5, 4.5);
  if (skip === 30) {
    return;
  }
  // Rejoin the same chord at the same point. Preserve the interpolation
  // order of Path.apply even when skipping more than one tick.
  let t = 0.7, x = 9.5, y = 4.5;
  for (let tick = 84; tick < 84 + skip; tick++) {
    const end = tick * DT + DT, fraction = (end - t) / (0.95 - t);
    x += (8.1 - x) * fraction;
    y += (4.7 - y) * fraction;
    t = end;
  }
  hand.feed(t, x, y, true);
  hand.feed(0.95, 8.1, 4.7);
}

function watchExits(pool) {
  const exits = [];
  pool.out = (side, lane, volume) => {
    if (pool.tick < 85) {
      exits.push(pool.tick, pool.dt, side, lane, volume);
    }
  };
  return exits;
}

// Frame t acts at the start of tick t. escaped[t] is the cumulative
// volume in m³ already out at that instant, before the contacts act.
export function recordFilm({ skip = 0 } = {}) {
  if (!Number.isInteger(skip) || skip < 0 || skip > 30) {
    throw new RangeError('Skip a whole number of ticks of the second stroke');
  }
  const pool = new Pool(), hoop = makeHoop({ x: 7.9, y: 2.9, inertia: 1.6 });
  const frames = Array.from({ length }, () => []);
  const escaped = new Float64Array(length + 1);
  const choice = { exits: watchExits(pool) };
  function add(contact, cell, change) {
    const tick = pool.tick, frame = frames[tick];
    if (frame.at(-1)?.contact !== contact) {
      frame.push({ tick, contact, cells: [], impulse: 0, work: 0 });
    }
    const push = frame.at(-1);
    push.cells.push(cell);
    push.impulse += area * Math.hypot(cell[1], cell[2]);
    push.work += change;
  }
  gesture(pool.hand, skip);
  observeHand(pool.hand, add);
  while (pool.tick < length) {
    if (pool.tick >= 60) {
      if (pool.tick === 90) {
        hoop.free();
      }
      hoop.couple(pool, (...cell) => add('hoop', cell, work(pool, cell)));
      const { load, omega, mode } = hoop.read();
      Object.assign(frames[pool.tick][0], { load, omega, mode });
    }
    pool.step();
    escaped[pool.tick] = pool.escaped;
    if (pool.tick === 85) {
      for (const key of fields) {
        choice[key] = pool[key].slice();
      }
    }
  }
  return { frames, escaped, skip, choice };
}

function equal(a, b) {
  return a.length === b.length && a.every((x, i) => Object.is(x, b[i]));
}

// Replay the original with the selected edit. Check both preparations
// up to the choice, before either candidate hoop push at tick 85.
function prefix(original, candidate) {
  const pool = new Pool(), exits = watchExits(pool);
  for (let tick = 0; tick < 85; tick++) {
    const expected = candidate.frames[tick];
    let index = 0;
    for (const push of original.frames[tick]) {
      if (candidate.skip && tick === 84 && push.contact === 'hand') {
        continue;
      }
      const other = expected[index++];
      if (!other || other.tick !== tick || other.contact !== push.contact) {
        return false;
      }
      if (
        push !== other && (push.cells.length !== other.cells.length ||
          !push.cells.every((cell, i) => equal(cell, other.cells[i])))
      ) {
        return false;
      }
      applyPush(pool, push);
    }
    if (index !== expected.length) {
      return false;
    }
    pool.step();
    if (pool.escaped !== candidate.escaped[pool.tick]) {
      return false;
    }
  }
  return equal(exits, candidate.choice.exits) &&
    fields.every((key) => equal(pool[key], candidate.choice[key]));
}

export function matches(original, live) {
  return original?.skip === 0 && live?.skip > 0 && prefix(original, original) && prefix(original, live);
}
