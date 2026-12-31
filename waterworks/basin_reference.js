// Run directly for the control readings. The OCaml test requests the
// same run in binary64, including the exact starting fields.
import assert from 'node:assert/strict';
import { DX, G, mixingAt, NX, NY, Pool } from '../site/freeboard/fluid.js';
import { makeHoop } from '../site/freeboard/hoop.js';
import { strip } from '../site/freeboard/strip.js';
import { normalFlux, waveSpeed } from '../site/motion.js';
import { FittedPool, JointSlabs } from './joint.js';
import { follow } from './experiment.js';

const size = NX * NY, ticks = 3, dt = 1 / 480;
const binary = Deno.args[0] === '--binary';

async function send(...fields) {
  if (binary) {
    for (const field of fields) {
      const values = field instanceof Float64Array ? field : Float64Array.from(field);
      let bytes = new Uint8Array(values.buffer, values.byteOffset, values.byteLength);
      while (bytes.length) {
        bytes = bytes.subarray(await Deno.stdout.write(bytes));
      }
    }
  }
}

// Rough water reaches all four mirrors. Mark both halves, including
// opposite corners and one interior cell with flow in both directions.
function prepare(Water, tickSeconds = dt) {
  const pool = new Water(Infinity, tickSeconds);
  for (let k = 0; k < size; k++) {
    const i = k % NX, j = Math.floor(k / NX);
    pool.h[k] = 1 + ((i + 2 * j) % 19) / 128;
    pool.mx[k] = ((i + 3 * j) % 7 - 3) / 32;
    pool.my[k] = ((2 * i + j) % 5 - 2) / 32;
    pool.sx[k] = i % 5 ? 0.1875 : -0.125;
    pool.sy[k] = j % 4 ? -0.25 : 0.21875;
  }
  const dye = new Float64Array(2 * size);
  dye[0] = 1;
  dye[size / 2 + NX / 2 + 1] = 0.25;
  dye[2 * size - 1] = 0.5;
  return { pool, dye, ...follow(pool, dye) };
}

// Integrate each reflected normal force about the upper left corner.
// A sealed wall transfers no water or tangential momentum.
function walls(pool) {
  let x = 0, y = 0, moment = 0;
  function inward(k, m, s, sign) {
    const h = pool.h[k], speed = waveSpeed(G, h, m / h, s / h);
    const q = JointSlabs.normalStress(h, m, s).mean;
    return sign * dt * DX * normalFlux(G, speed, h, h, -sign * m, sign * m, q, q);
  }
  for (const sign of [1, -1]) {
    for (let j = 0; j < NY; j++) {
      const k = j * NX + (sign > 0 ? 0 : NX - 1);
      const f = inward(k, pool.mx[k], pool.sx[k], sign);
      x += f;
      moment -= (j + 0.5) * DX * f;
    }
    for (let i = 0; i < NX; i++) {
      const k = i + (sign > 0 ? 0 : size - NX);
      const f = inward(k, pool.my[k], pool.sy[k], sign);
      y += f;
      moment += (i + 0.5) * DX * f;
    }
  }
  return [x, y, moment];
}

const { pool, dye, observer } = prepare(JointSlabs);
const ordinary = prepare(Pool);
const state = () => send(pool.h, pool.mx, pool.my, pool.sx, pool.sy, dye);
await send([NX, NY, DX, dt, ticks], Float64Array.from({ length: size }, (_, k) => mixingAt(k)));
await state();
for (let step = 1; step <= ticks; step++) {
  const wall = walls(pool);
  pool.step(observer);
  ordinary.pool.step(ordinary.observer);
  assert.equal(pool.dt, dt);
  assert.equal(ordinary.pool.dt, dt);
  assert.equal(pool.escaped + ordinary.pool.escaped, 0);
  const { x, y } = pool.record;
  await send(wall, x.mass, x.contrast, y.mass, y.contrast);
  await state();
}
await send([ordinary.pool.h[0]]);
if (!binary) {
  console.log(
    'Corner depth (m), JointSlabs',
    pool.h[0],
    'ordinary Pool (different rule)',
    ordinary.pool.h[0],
  );
}

// Replay the same preparation over a longer tick. Both solvers
// choose their own accepted water steps within that interval.
const longer = prepare(JointSlabs, 1 / 120);
const accepted = [];
longer.observer.afterMix = (_p, duration) => accepted.push(duration);
longer.pool.step(longer.observer);
assert.ok(accepted.length > 1);
const { h, mx, my, sx, sy } = longer.pool;
await send([accepted.length, ...accepted], h, mx, my, sx, sy, longer.dye);
if (!binary) {
  console.log('Accepted water steps (s) in one 120 Hz tick', accepted);
}

// Standalone depth-resolved strip. Only the two neighbours of the
// middle row move initially. The ends stay outside its dependence.
const left = { a: 0.8, b: 0.4, c: -0.2 }, right = { a: -0.6, b: 0.5, c: 0.15 };
await send([left.a, left.b, left.c, right.a, right.b, right.c]);
for (const refit of ['none', 'all']) {
  const { history } = strip(8, { left, right }, dt, ticks, { refit });
  const mixed = history.map((row) => row.mixed);
  await send(mixed);
  if (!binary) {
    console.log('Eight-layer strip, middle momentum (m²/s), refit', refit, mixed);
  }
}

// Opposite currents in the two halves. Let each model evolve freely
// for a quarter second before either hoop touches the water.
function spin(Water, sign) {
  const water = new Water(Infinity, 1 / 240);
  water.h.fill(1);
  for (let k = 0; k < size; k++) {
    const x = (k % NX + 0.5) * DX - 5, y = (Math.floor(k / NX) + 0.5) * DX - 2.5;
    const r = Math.hypot(x, y);
    const rate = sign * 0.25 * (r <= 2 ? 1 : r < 2.4 ? Math.cos(Math.PI * (r - 2) / 0.8) ** 2 : 0);
    water.sx[k] = -rate * y;
    water.sy[k] = rate * x;
  }
  let steps = 0;
  const clock = {
    afterMix(_pool, duration) {
      assert.equal(duration, 1 / 240);
      steps++;
    },
  };
  for (let i = 0; i < 60; i++) {
    water.step(clock);
  }
  assert.equal(steps, 60);
  assert.equal(water.escaped, 0);
  return water;
}

function probe(water, mode) {
  const copy = { tickSeconds: 1 / 120 };
  for (const key of ['h', 'mx', 'my', 'sx', 'sy']) {
    copy[key] = water[key].slice();
  }
  const hoop = makeHoop({ mode });
  hoop.couple(copy);
  return hoop.read();
}

if (!binary) {
  console.log('One 120 Hz contact after 60 steps at 240 Hz. Work is per water density.');
  console.log(
    'Sign  Water       Free speed (rad/s), free water work, powered shaft work, powered water work',
  );
}
for (const sign of [1, -1]) {
  for (const Water of [Pool, FittedPool, JointSlabs]) {
    const water = spin(Water, sign);
    const free = probe(water, 'free'), powered = probe(water, 'powered');
    const result = [free.omega, free.waterWork, powered.shaftWork, powered.waterWork];
    await send(result);
    if (!binary) {
      console.log(sign > 0 ? '+1' : '-1', Water.name.padEnd(11), ...result);
    }
  }
}
