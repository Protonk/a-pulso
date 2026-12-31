// One invocation prepares a cut or runs a batch from a single saved cut.
// Trial reads this stream in order. Nothing goes to stdout except data.
import { DX, NX, NY, Pool } from '../site/freeboard/fluid.js';
import { capture, prepare, run } from './pool.js';
import { contrast } from './bottle.js';
import { sources } from './source.js';

const magic = new TextEncoder().encode('WWPOOL01');
const marked = new TextEncoder().encode('WWDYE001');
const cells = NX * NY;
const header = 8 + 32 + 7 * 8;
const size = header + 5 * cells * 8;
const labelledSize = size + (5 + 2 * cells) * 8;

// Identify the equations, bed, contacts and adapter even outside a Git checkout.
async function revision() {
  const sources = [
    './pool.js',
    './transfers.js',
    './dye.js',
    './dose.js',
    '../site/waterworks/transfers.js',
    '../site/waterworks/dye.js',
    '../site/waterworks/dose.js',
    './bottle.js',
    './source.js',
    '../site/freeboard/fluid.js',
    '../site/freeboard/hoop.js',
    '../site/freeboard/dimensions.js',
    '../site/freeboard/reading.js',
    '../site/motion.js',
  ];
  const files = await Promise.all(sources.map((name) => Deno.readFile(new URL(name, import.meta.url))));
  return new Uint8Array(await crypto.subtle.digest('SHA-256', await new Blob(files).arrayBuffer()));
}

async function send(bytes) {
  while (bytes.length) {
    bytes = bytes.subarray(await Deno.stdout.write(bytes));
  }
}

function snapshot(water, version, result, gate, closed) {
  const bytes = new Uint8Array(result ? labelledSize : size);
  bytes.set(result ? marked : magic);
  bytes.set(version, 8);
  new Float64Array(bytes.buffer, 40, 7).set([
    NX,
    NY,
    DX,
    water.tick,
    water.hz,
    Number(water.xFirst),
    water.escaped,
  ]);
  new Float64Array(bytes.buffer, header).set(water.fields);
  if (result) {
    const state = new Float64Array(bytes.buffer, size);
    state.set(gate ? [gate.face, gate.above, gate.open, closed, result.nextCrest] : [-1, 0, 0, 0, 0]);
    state.set(result.dye, 5);
  }
  return bytes;
}

function restore(bytes, version) {
  const dyed = bytes.length === labelledSize;
  if ((!dyed && bytes.length !== size) || !(dyed ? marked : magic).every((v, i) => bytes[i] === v)) {
    throw new Error('Wrong snapshot format');
  }
  if (!version.every((v, i) => bytes[8 + i] === v)) {
    throw new Error('The saved release belongs to a different solver revision');
  }
  const [nx, ny, dx, tick, hz, order, escaped] = new Float64Array(bytes.buffer, 40, 7);
  if (nx !== NX || ny !== NY || dx !== DX || (order !== 0 && order !== 1)) {
    throw new Error('Unknown grid or sweep order');
  }
  const water = {
    tick,
    hz,
    xFirst: order === 1,
    escaped,
    fields: new Float64Array(bytes.buffer, header, 5 * cells),
  };
  const state = dyed ? new Float64Array(bytes.buffer, size, 5 + 2 * cells) : undefined;
  return { water, state };
}

function readings(steps) {
  const count = steps.reduce((n, step) => n + 3 + step.rim.length + 2 * step.sends.length, 1);
  const data = new Float64Array(count);
  let i = 0;
  data[i++] = steps.length;
  for (const { time, dt, rim, sends } of steps) {
    data[i++] = time;
    data[i++] = dt;
    data.set(rim, i);
    i += rim.length;
    data[i++] = sends.length;
    for (const { face, volume } of sends) {
      data[i++] = face;
      data[i++] = volume;
    }
  }
  return new Uint8Array(data.buffer);
}

if (new Uint8Array(new Uint16Array([1]).buffer)[0] !== 1) {
  throw new Error('This worker requires a little-endian host');
}
// A Deno experiment can hand an ordinary pool to Trial.load between ticks.
// Take the copy now, before the first asynchronous read.
export async function releaseBytes(pool) {
  const water = capture(pool);
  return snapshot(water, await revision());
}

function observations({ balance, mixing, readings }) {
  const data = [
    balance.initial,
    balance.offered,
    balance.delivered,
    balance.retained,
    balance.remaining,
    balance.escaped,
    balance.residual,
    mixing.horizontal,
    mixing.exchange,
    mixing.refill,
  ];
  for (const { crest, concentration, crossing, sends } of readings) {
    data.push(crest);
    if (concentration !== undefined) {
      data.push(concentration);
    }
    if (crossing) {
      for (const d of [crossing.upper, crossing.lower]) {
        data.push(d.plus, d.minus, d.dyePlus, d.dyeMinus);
      }
      data.push(Number(crossing.counterflow));
    }
    for (const s of sends) {
      data.push(s.mg);
    }
  }
  return new Uint8Array(Float64Array.from(data).buffer);
}

async function labelled(water, state, version, trial, plan) {
  const { gate, doses, curtain, trace } = plan;
  const settings = plan.settings?.map(([time, crest]) => ({ time, crest: crest ?? Infinity }));
  let nextCrest;
  // Explicitly switching to a recording replaces the pending decision.
  // Otherwise a live restart needs the same gate and remembers its next action.
  if (state && state[0] !== -1 && settings === undefined) {
    const [face, above, open, closed, next] = state;
    if (
      gate?.face !== face || gate.above !== above || gate.open !== open || trial.crest !== closed ||
      (next !== open && next !== closed)
    ) {
      throw new Error('The pending gate needs its original rule and closed setting');
    }
    nextCrest = next;
  }
  const result = contrast(water, {
    ...trial,
    doses,
    curtain,
    gate,
    settings,
    nextCrest,
    initial: state?.subarray(5),
  });
  let weights;
  if (trace) {
    const { after, until } = trace;
    const faces = new Set(trace.faces);
    if (
      after < trial.start / trial.hz || until < after ||
      until > trial.end / trial.hz || !faces.size ||
      trace.faces.some((f) => !Number.isInteger(f) || f < 0 || f >= 2 * (NX + NY))
    ) {
      throw new RangeError('Choose outlet faces and a window within the requested release');
    }
    // Trace the decisions already made, even when a dose controlled the gate.
    if (until <= result.water.tick / trial.hz) {
      const fixed = result.readings.map(({ time, crest }) => ({ time, crest }));
      weights = sources(
        water,
        { ...trial, end: result.water.tick, settings: fixed },
        (s, time) => time > after && time <= until && faces.has(s.face),
      );
    }
  }
  await send(snapshot(result.water, version, result, gate, trial.crest));
  await send(readings(result.steps));
  await send(observations(result));
  if (weights) {
    await send(new Uint8Array(weights.buffer));
  }
}

async function main([command, ...args]) {
  if (command === 'prepare' && args.length === 2) {
    const [tick, budget] = args.map(Number);
    const version = await revision();
    await send(snapshot(prepare({ tick, budget }).water, version));
  } else if (command === 'counterflow' && !args.length) {
    const pool = new Pool();
    pool.sy.fill(0.192);
    await send(await releaseBytes(pool));
  } else if (command === 'run' && !args.length) {
    // Trial sends one fixed-size snapshot followed by the whole JSON batch.
    const bytes = new Uint8Array(await new Response(Deno.stdin.readable).arrayBuffer());
    const cut = marked.every((v, i) => bytes[i] === v) ? labelledSize : size;
    const version = await revision();
    const { water, state } = restore(bytes.subarray(0, cut), version);
    const trials = JSON.parse(new TextDecoder().decode(bytes.subarray(cut)));
    for (const { bottle, ...trial } of trials) {
      if (trial.crest === null) {
        trial.crest = Infinity;
      }
      if (bottle === null) {
        if (state) {
          throw new Error('A marked pool needs a bottle plan');
        }
        const result = run(water, trial);
        await send(snapshot(result.water, version));
        await send(readings(result.steps));
      } else {
        await labelled(water, state, version, trial, bottle);
      }
    }
  } else {
    throw new Error('Expected prepare, counterflow or a run batch');
  }
}

if (import.meta.main) {
  try {
    await main(Deno.args);
  } catch (error) {
    console.error(error.message);
    Deno.exit(1);
  }
}
