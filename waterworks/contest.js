// deno run waterworks/contest.js [--ticks 180] [--subdivisions 2] [--skip] [--detach]
// Use --rim-dose or --near-dose to mark a fixed outlet before the second stroke.
// Use the same live controls for the six JS pools and for contest.ml.
import { parseArgs } from 'node:util';
import { CREST, REST } from '../site/freeboard/dimensions.js';
import { DT, DX, firstLane, Hand, mixingAt, NX, NY, Pool } from '../site/freeboard/fluid.js';
import { makeHoop } from '../site/freeboard/hoop.js';
import { Slabs } from '../site/freeboard/stress.js';
import { observeHand } from '../site/waterworks/record.js';
import { doseAt } from './dose.js';
import { follow, inventory } from './experiment.js';
import { CornerPool, FittedPool, JointPool, JointSlabs } from './joint.js';

const size = NX * NY, choice = 84;

// Use the same site for every pool, even when its first spill is elsewhere.
// Only the tracer moves earlier. Both contact edits stay at tick 84.
function marking({ rimDose, nearDose }) {
  if (rimDose && nearDose) {
    throw new RangeError('Choose only one of --rim-dose and --near-dose');
  }
  let disk = { x: 9.82, y: 3.20, radius: 0.06, tick: choice };
  if (rimDose) {
    disk = { x: (NX - 0.5) * DX, y: 67.5 * DX, radius: 0.01, tick: 72 };
  } else if (nearDose) {
    disk = { x: 172.5 * DX, y: (NY - 0.5) * DX, radius: 0.01, tick: 72 };
  }
  const dose = new Float64Array(size);
  const { delivered } = doseAt({ ...disk, layer: 'upper', mg: 1 }, 1 / DT)(dose, disk.tick);
  return { dose, delivered, mark: disk.tick };
}

function kinetic({ h, mx, my, sx, sy }) {
  let total = 0;
  for (let k = 0; k < size; k++) {
    total += (mx[k] ** 2 + my[k] ** 2 + sx[k] ** 2 + sy[k] ** 2) / h[k];
  }
  return total * DX * DX / 2;
}

function check(label, difference) {
  if (!(Math.abs(difference) < 1e-10)) {
    throw new Error(`${label} imbalance ${difference}`);
  }
}

// The hand's reserve and the motor always see 120 Hz. The split and
// joint pools keep their own water clocks and an unused built-in hand.
function contacts({ skip, detach }, record) {
  const hand = new Hand(), hoop = makeHoop({ x: 7.9, y: 2.9, inertia: 1.6 });
  hand.feed(0, 6.8, 1.8, true);
  hand.feed(0.45, 9.5, 4.5);
  const t = skip ? choice * DT + DT : 0.7, f = (t - 0.7) / (0.95 - 0.7);
  hand.feed(t, 9.5 + (8.1 - 9.5) * f, 4.5 + (4.7 - 4.5) * f, true);
  hand.feed(0.95, 8.1, 4.7);
  if (record) {
    observeHand(hand, (_contact, cell) => record(...cell));
  }

  function push(tick, { h, mx, my, sx, sy }) {
    const water = { tickSeconds: DT, h, mx, my, sx, sy };
    if (tick >= 60 && (!detach || tick < choice)) {
      if (tick === 90) {
        hoop.free();
      }
      const before = kinetic(water), work = hoop.read().waterWork;
      hoop.couple(water, record);
      check('Hoop work', kinetic(water) - before - (hoop.read().waterWork - work));
    }
    const before = kinetic(water), work = hand.work;
    hand.apply(water, tick * DT + DT);
    check('Hand work', kinetic(water) - before - (hand.work - work));
  }
  function read() {
    const { waterWork, omega } = hoop.read();
    return { handWork: hand.work, hoopWork: waterWork, omega };
  }
  return { push, read };
}

function checkClock(ticks, subdivisions) {
  if (
    !Number.isSafeInteger(ticks) || ticks < 0 || !Number.isSafeInteger(subdivisions) ||
    subdivisions < 1 || !Number.isSafeInteger(ticks * subdivisions)
  ) {
    throw new RangeError('Choose whole contact ticks and positive water subdivisions');
  }
}

export function trial(Water, options = {}) {
  const { ticks = 180, subdivisions = 2 } = options;
  checkClock(ticks, subdivisions);
  const pool = new Water(CREST, DT / subdivisions);
  const controls = contacts(options);
  const { dose, delivered, mark } = marking(options);
  const faces = new Float64Array(pool.boundary.length), volumes = new Float64Array(faces.length);
  const dye = new Float64Array(2 * size);
  let first = null, minimum = REST, steps = 0, remaining;
  const clock = {
    afterSpill(p, dt) {
      steps++;
      remaining -= dt;
      if (first === null && p.escaped > 0) {
        first = (p.tick + 1) * p.tickSeconds - remaining;
      }
      for (let k = 0; k < size; k++) {
        minimum = Math.min(minimum, p.h[k]);
      }
    },
  };
  const { observer, balance } = follow(pool, dye, 'donor', clock);
  const discharge = pool.out;
  pool.out = (side, lane, volume) => {
    const face = firstLane(side) + lane;
    if (first === null) {
      faces[face] = 1;
    }
    volumes[face] += volume;
    discharge(side, lane, volume);
  };

  for (let tick = 0; tick < ticks; tick++) {
    if (tick === mark) {
      dye.set(dose);
    }
    controls.push(tick, pool);
    for (let j = 0; j < subdivisions; j++) {
      remaining = pool.tickSeconds;
      pool.step(observer);
    }
  }
  pool.out = null;
  const { lower, escaped } = inventory(dye, balance, ticks > mark ? delivered : 0, 'upper');
  const { energy, mass } = pool.inspect();
  check('Volume', mass + pool.escaped - REST * size * DX * DX);
  check('Outlets', volumes.reduce((a, b) => a + b, 0) - pool.escaped);
  if (!(minimum > 0 && Number.isFinite(energy))) {
    throw new Error('Invalid water');
  }
  const summary = { steps, first, minimum, lower, escaped, ...controls.read() };
  return { pool, dye, faces, volumes, summary };
}

// contest.ml reads little-endian binary64. One frame in each direction
// per contact. Send the actual additions in order, before rounding into
// the water, so two visits to a single cell stay distinguishable.
function send(...arrays) {
  for (const array of arrays) {
    const field = array instanceof Float64Array ? array : Float64Array.from(array);
    let bytes = new Uint8Array(field.buffer, field.byteOffset, field.byteLength);
    while (bytes.length) {
      bytes = bytes.subarray(Deno.stdout.writeSync(bytes));
    }
  }
}

function worker(options) {
  if (new Uint8Array(Uint16Array.of(1).buffer)[0] !== 1) {
    throw new Error('Expected little-endian binary64');
  }
  const { ticks, subdivisions } = options;
  checkClock(ticks, subdivisions);
  const { dose, mark } = marking(options);
  send(
    [NX, NY, DX, REST, CREST, DT, ticks, subdivisions, mark],
    Float64Array.from({ length: size }, (_, k) => mixingAt(k)),
    dose,
  );
  const state = new Float64Array(5 * size);
  const water = {};
  for (const [i, key] of ['h', 'mx', 'my', 'sx', 'sy'].entries()) {
    water[key] = state.subarray(i * size, (i + 1) * size);
  }
  const impacts = [];
  const controls = contacts(options, (...cell) => impacts.push(...cell));
  for (let tick = 0; tick < ticks; tick++) {
    let pending = new Uint8Array(state.buffer);
    while (pending.length) {
      const count = Deno.stdin.readSync(pending);
      if (!count) {
        throw new Error(`Missing water at tick ${tick}`);
      }
      pending = pending.subarray(count);
    }
    impacts.length = 0;
    controls.push(tick, water);
    const { handWork, hoopWork, omega } = controls.read();
    send([impacts.length / 5, handWork, hoopWork, omega], impacts);
  }

  // This run has its own contacts. It never sees the OCaml water.
  if (options.reference) {
    const { pool, dye, faces, volumes, summary } = trial(JointSlabs, options);
    const { steps, first, minimum, lower, escaped, handWork, hoopWork, omega } = summary;
    send(
      [steps, first ?? -1, pool.escaped, escaped, lower, minimum, handWork, hoopWork, omega],
      faces,
      volumes,
      pool.h,
      pool.mx,
      pool.my,
      pool.sx,
      pool.sy,
      dye,
    );
  }
}

function compare(options) {
  const { ticks, subdivisions, skip, detach } = options;
  const { delivered, mark } = marking(options);
  console.log(`${ticks} contacts at ${1 / DT} Hz, water ${subdivisions / DT} Hz before subdivision.`);
  if (mark !== choice && ticks > mark) {
    const face = options.rimDose ? 'right face 259' : 'near face 460';
    console.log(`Tick ${mark} upper dose ${delivered} mg beside ${face}, before contacts.`);
  }
  if (ticks > choice) {
    const hoop = detach ? 'detached (speed frozen)' : 'kept';
    const dose = mark !== choice ? '' : `upper dose ${delivered} mg, `;
    console.log(
      `Tick ${choice} ${dose}hand push ${skip ? 'skipped' : 'kept'}, hoop ${hoop}.`,
    );
  }
  console.log(
    'Work on water per unit density. First faces on far/right/near/left start at',
    [0, 1, 2, 3].map(firstLane).join('/'),
  );
  console.log(
    'Water       Steps    First s      Out L      Out µg   Lower µg     Min m      Hand      Hoop     rad/s First faces',
  );
  for (const Water of [Pool, Slabs, JointSlabs, JointPool, FittedPool, CornerPool]) {
    const { pool, faces, summary } = trial(Water, options);
    const { steps, first, minimum, lower, escaped, handWork, hoopWork, omega } = summary;
    const lanes = Array.from(faces.keys()).filter((i) => faces[i]).join(',') || '-';
    const readings = [1000 * lower, minimum, handWork, hoopWork, omega];
    console.log(
      Water.name.padEnd(11),
      String(steps).padStart(5),
      (first?.toFixed(7) ?? '-').padStart(10),
      (1000 * pool.escaped).toFixed(6).padStart(10),
      (1000 * escaped).toExponential(4).padStart(11),
      ...readings.map((x) => x.toFixed(6).padStart(9)),
      lanes,
    );
  }
}

if (import.meta.main) {
  const { values } = parseArgs({
    args: Deno.args,
    options: {
      ticks: { type: 'string', default: '180' },
      subdivisions: { type: 'string', default: '2' },
      skip: { type: 'boolean' },
      detach: { type: 'boolean' },
      'rim-dose': { type: 'boolean' },
      'near-dose': { type: 'boolean' },
      worker: { type: 'boolean' },
      reference: { type: 'boolean' },
    },
  });
  const ticks = Number(values.ticks), subdivisions = Number(values.subdivisions);
  const options = {
    ...values,
    ticks,
    subdivisions,
    rimDose: values['rim-dose'],
    nearDose: values['near-dose'],
  };
  if (values.worker) {
    worker(options);
  } else if (values.reference) {
    throw new RangeError('Use --reference with --worker');
  } else {
    compare(options);
  }
}
