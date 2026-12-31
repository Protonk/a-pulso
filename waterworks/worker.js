// One invocation prepares a cut or runs a batch from a single saved cut.
// Trial reads this stream in order. Nothing goes to stdout except data.
import { DX, NX, NY } from '../site/freeboard/fluid.js';
import { capture, prepare, run } from './pool.js';

const magic = new TextEncoder().encode('WWPOOL01');
const cells = NX * NY;
const header = 8 + 32 + 7 * 8;
const size = header + 5 * cells * 8;

// Identify the equations, bed, contacts and adapter even outside a Git checkout.
async function revision() {
  const sources = [
    './pool.js',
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

function snapshot(water, version) {
  const bytes = new Uint8Array(size);
  bytes.set(magic);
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
  return bytes;
}

function restore(bytes, version) {
  if (bytes.length !== size || !magic.every((v, i) => bytes[i] === v)) {
    throw new Error('Wrong snapshot format');
  }
  if (!version.every((v, i) => bytes[8 + i] === v)) {
    throw new Error('The saved release belongs to a different solver revision');
  }
  const [nx, ny, dx, tick, hz, order, escaped] = new Float64Array(bytes.buffer, 40, 7);
  if (nx !== NX || ny !== NY || dx !== DX || (order !== 0 && order !== 1)) {
    throw new Error('Unknown grid or sweep order');
  }
  return { tick, hz, xFirst: order === 1, escaped, fields: new Float64Array(bytes.buffer, header) };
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

async function main([command, ...args]) {
  if (command === 'prepare' && args.length === 2) {
    const [tick, budget] = args.map(Number);
    const version = await revision();
    await send(snapshot(prepare({ tick, budget }).water, version));
  } else if (command === 'run' && args.length > 0 && args.length % 6 === 0) {
    const bytes = new Uint8Array(await new Response(Deno.stdin.readable).arrayBuffer());
    const version = await revision();
    const water = restore(bytes, version);
    for (let i = 0; i < args.length; i += 6) {
      const [start, hz, order, end, budget, crest] = args.slice(i, i + 6).map(Number);
      if (order !== 0 && order !== 1) {
        throw new Error('Unknown sweep order');
      }
      const result = run(water, { start, hz, xFirst: order === 1, end, budget, crest });
      await send(snapshot(result.water, version));
      await send(readings(result.steps));
    }
  } else {
    throw new Error('Expected prepare tick budget or run (start hz xFirst end budget crest)...');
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
