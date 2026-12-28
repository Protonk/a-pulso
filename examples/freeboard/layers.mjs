// The pool at release, with its two layers kept, interchanged or reflected.
// Run with node examples/freeboard/layers.mjs from the repository root.
import assert from 'node:assert/strict';
import { DT, DX, G, NX, NY, Pool } from '../../site/freeboard/fluid.js';
import { DROP, REST } from '../../site/freeboard/dimensions.js';
import { Runoff } from '../../site/freeboard/runoff.js';
import {
  exchange,
  flux,
  massFlux,
  middle,
  normalFlux,
  shearFace,
  shearFlux,
  surfaceVelocity,
  tangentFlux,
  waveSpeed,
} from '../../site/motion.js';

function near(a, b, tolerance = 1e-12) {
  assert.ok(Math.abs(a - b) < tolerance, `${a} vs ${b}`);
}

// A pressure shortcut at one wall used to produce motion of order 10⁻¹⁶
// at some depths. The first nonzero reading is itself an observation.
for (const depth of [0.11, 1.14, 1.25, 1.3, 1.42]) {
  const still = new Pool();
  still.h.fill(depth);
  for (let i = 0; i < 2; i++) {
    still.step();
    for (const grid of [still.stage, still]) {
      assert.ok(grid.h.every((h) => h === depth));
      for (const field of [grid.mx, grid.my, grid.sx, grid.sy]) {
        assert.ok(field.every((v) => v === 0));
      }
    }
  }
}

// Independently transport two half-depth slabs. The layers can have
// opposite donors even at zero mean flow.
for (
  const [h, H, m, M, s, S] of [
    [1, 1, 0, 0, 0.7, 0.3],
    [1.2, 0.8, -0.7, 0.4, -0.4, 0.1],
    [0.9, 0.9, 0.8, -0.8, -0.5, 0.5],
  ]
) {
  const speed = Math.max(waveSpeed(G, h, m / h, s / h), waveSpeed(G, H, M / H, S / H));
  const normal = normalFlux(G, speed, h, H, m, M, flux(m, s, m / h, s / h), flux(M, S, M / H, S / H));
  const shear = shearFlux(speed, m / h, M / H, s, S);
  const left = Pool.normalStress(h, m, s), right = Pool.normalStress(H, M, S);
  const fitted = normalFlux(G, speed, h, H, m, M, left.mean, right.mean);
  const difference = shearFace(speed, s, S, left.contrast, right.contrast);
  for (const sign of [-1, 1]) {
    const u = (m + sign * s) / h, v = (M + sign * S) / H;
    const q = (h * u + H * v - speed * (H - h)) / 4;
    const pressure = G * (h * h + H * H) / 8;
    const force = pressure + (h * u * u + H * v * v - speed * (H * v - h * u)) / 4;
    near(2 * q, massFlux(m, M, speed, h, H) + sign * middle(s, S));
    near(2 * force, normal + sign * shear);
    const first = left.mean + sign * left.contrast, second = right.mean + sign * right.contrast;
    assert.ok(first >= h * u * u && second >= H * v * v);
    near(fitted + sign * difference, normalFlux(G, speed, h, H, h * u, H * v, first, second));
    near(tangentFlux(2 * q, h, H, 2 * h, -3 * H), q * (q > 0 ? 2 : -3));
  }
}

// Reconstruct the layer averages independently, by integrating cos z and
// cos 3z over each half of a quarter period. Check two different local clocks.
function moments(h, a, b, t) {
  const angle = Math.PI / 4;
  const time = 0.09 * (REST / h) ** 2 * t;
  const primitive = (z) => a * Math.exp(-time) * Math.sin(z) + b * Math.exp(-9 * time) * Math.sin(3 * z) / 3;
  const top = primitive(angle) / angle;
  const bottom = (primitive(2 * angle) - primitive(angle)) / angle;
  return [h * (top + bottom) / 2, h * (top - bottom) / 2];
}
const column = new Pool();
for (const [i, h, a, b] of [[0, REST, 1, 0], [1, 0.75, 0.3, -0.9], [2, 1.4, 1, 3]]) {
  // Integrate the squared profile separately in each half, before fitting it back.
  const [m, s] = moments(h, a, b, 0);
  const stress = Pool.normalStress(h, m, s), swapped = Pool.normalStress(h, m, -s);
  near(stress.mean - swapped.mean, Math.PI ** 2 / 8 * (5 - 4 * Math.SQRT2) * m * s / h);
  for (const sign of [1, -1]) {
    let sum = 0;
    const count = 8192;
    for (let n = 0; n < count; n++) {
      const z = Math.PI / 4 * ((1 - sign) / 2 + (n + 0.5) / count);
      sum += (a * Math.cos(z) + b * Math.cos(3 * z)) ** 2;
    }
    near(stress.mean + sign * stress.contrast, h * sum / count, 1e-7);
  }
  column.h[i] = h;
  [column.mx[i], column.sx[i]] = moments(h, a, b, 0);
  [column.my[i], column.sy[i]] = moments(h, b, a, 0);
}
near(column.mx[2], 0);
const initial = column.inspect().energy;
column.mix(0.125);
column.mix(0.375);
assert.ok(column.inspect().energy < initial && column.mx[2] > 0);
for (const [i, a, b] of [[0, 1, 0], [1, 0.3, -0.9], [2, 1, 3]]) {
  const [x, dx] = moments(column.h[i], a, b, 0.5), [y, dy] = moments(column.h[i], b, a, 0.5);
  const h = column.h[i], t = 0.09 * (REST / h) ** 2 * 0.5;
  near(surfaceVelocity(x / h, dx / h), a * Math.exp(-t) + b * Math.exp(-9 * t));
  near(column.mx[i], x);
  near(column.sx[i], dx);
  near(column.my[i], y);
  near(column.sy[i], dy);
}

// A countercurrent transports momentum at zero mean. Repartitioning
// preserves the donor's velocity for either sign of the excess.
near(flux(0, 2, 0, 0.5), 1);
for (const e of [-0.2, 0.2]) {
  const h = 1.2, m = -0.6, s = 0.7, sign = Math.sign(e);
  const after = exchange(h, m, s, e);
  near((m + sign * after) / h, (m + sign * s) / (h + Math.abs(e)));
}
const hand = new Pool();
hand.sx.fill(0.08);
hand.my.fill(-0.2);
const before = hand.inspect().energy;
hand.hand.push(hand, 5, 2.5, 0.6, 0.8, 0.07, 8);
near(hand.inspect().energy - before, hand.hand.work, 1e-10);
const spill = new Runoff();
spill.emit(0, 0, 0, 0.001, 0.42, -0.1, 0.07);
near(spill.exit[0] ** 2, 0.42 ** 2 + 2 * G * DROP);

// End both strokes before the experiment. Everyone starts with a copy of
// the same five fields, at the same tick (the sweep order alternates).
function release(x, toX, delay) {
  const pool = new Pool();
  pool.hand.feed(0, x, 4, true);
  pool.hand.feed(0.32, toX, 1);
  pool.hand.feed(delay, toX, 1, true);
  pool.hand.feed(delay + 0.32, x, 4);
  while (pool.tick < Math.round((delay + 0.325) / DT)) {
    pool.step();
  }
  assert.equal(pool.escaped, 0);
  return pool;
}

function copy(pool) {
  const other = new Pool();
  other.tick = pool.tick;
  for (const key of ['h', 'mx', 'my', 'sx', 'sy']) {
    other[key].set(pool[key]);
  }
  return other;
}

// Invert the moments for the depth-scaled coefficients ha, hb. The mean
// square of a cos z + b cos 3z over 0 ≤ z ≤ π/2 is (a²+b²)/2.
function profileKinetic(pool) {
  function square(m, s) {
    const y = Math.SQRT2 / 4 * (s - (Math.SQRT2 - 1) * m);
    return (Math.PI / 2) ** 2 * ((m + y) ** 2 + 9 * y ** 2);
  }
  let total = 0;
  for (let k = 0; k < NX * NY; k++) {
    total += (square(pool.mx[k], pool.sx[k]) + square(pool.my[k], pool.sy[k])) / pool.h[k];
  }
  return total * DX * DX / 4;
}

function layerKinetic(pool) {
  let total = 0;
  for (let k = 0; k < NX * NY; k++) {
    total += (pool.mx[k] ** 2 + pool.my[k] ** 2 + pool.sx[k] ** 2 + pool.sy[k] ** 2) / pool.h[k];
  }
  return total * DX * DX / 2;
}

function litres(pool) {
  const spent = pool.hand.totalImpulse;
  while (pool.time < 3.5) {
    pool.step();
  }
  assert.equal(pool.hand.totalImpulse, spent);
  return 1000 * pool.escaped;
}

// Check the sequence before either rim gets wet. Run the same three
// releases with vertical mixing removed only after the edit.
function controls(pools) {
  const without = pools.map(copy);
  for (const p of without) {
    p.mix = () => {};
  }
  const [kept, swapped] = pools.map(copy);
  kept.step();
  swapped.step();
  assert.deepEqual(kept.h, swapped.h);
  assert.ok(kept.my.some((m, k) => Math.abs(m - swapped.my[k]) > 0.0005));
  kept.step();
  swapped.step();
  assert.ok(kept.h.some((h, k) => Math.abs(h - swapped.h[k]) > 1e-5));
  assert.equal(kept.escaped + swapped.escaped, 0);

  const [a, b] = without;
  // A swap changes the fitted stress before viscosity gets a turn.
  a.step();
  b.step();
  assert.deepEqual(a.h, b.h);
  assert.ok(a.my.some((m, k) => Math.abs(m - b.my[k]) > 0.0005));
  a.step();
  b.step();
  assert.ok(a.h.some((h, k) => Math.abs(h - b.h[k]) > 1e-5));
  assert.equal(a.escaped + b.escaped, 0);
  const spill = without.map(litres);
  assert.deepEqual(spill.map((v) => v.toFixed(3)), ['10.292', '11.877', '10.200']);
  console.log('Litres without mixing after release', spill.map((n) => n.toFixed(3)).join('  '));
}

function experiment(kept, checkControls = false) {
  const swapped = copy(kept), reflected = copy(kept);
  for (let k = 0; k < NX * NY; k++) {
    swapped.sx[k] *= -1;
    swapped.sy[k] *= -1;

    // Reflect the contrast in the line of the mean. At zero mean negate it.
    // This also preserves the speed at every depth (Water.reflected_speed).
    const x = kept.mx[k], y = kept.my[k], p = kept.sx[k], q = kept.sy[k];
    const norm = x * x + y * y, dot = x * p + y * q;
    const c = norm === 0 ? 0 : 2 * dot / norm;
    const r = c * x - p, s = c * y - q;
    near(r * r + s * s, p * p + q * q);
    near(x * r + y * s, dot);
    reflected.sx[k] = r;
    reflected.sy[k] = s;
  }
  const pools = [kept, swapped, reflected];
  for (const pool of [swapped, reflected]) {
    for (const key of ['h', 'mx', 'my']) {
      assert.deepEqual(pool[key], kept[key]);
    }
    near(layerKinetic(pool), layerKinetic(kept));
  }
  const profiles = pools.map(profileKinetic);
  near(profiles[2], profiles[0]);
  console.log('Same depth, mean velocity and two-layer kinetic energy at', kept.time, 's.');
  console.log('Kept, swapped, reflected');
  console.log('Layer kinetic energies at release', pools.map((p) => layerKinetic(p).toFixed(4)).join('  '));
  console.log('Profile kinetic energies at release', profiles.map((n) => n.toFixed(4)).join('  '));
  if (checkControls) {
    controls(pools);
  }
  const spill = pools.map(litres);
  console.log('Litres over the rim by 3.5 s', spill.map((n) => n.toFixed(3)).join('  '));
  return { profiles, spill };
}

const a = experiment(release(5, 5, 1.35), true);
assert.ok(a.profiles[1] > a.profiles[0] + 0.3);
assert.ok(a.spill[1] > a.spill[0] + 0.35 && a.spill[0] > 8);
assert.ok(a.spill[0] > a.spill[2] + 0.05);

// Reflection increases the spill on a slant.
const b = experiment(release(3, 4, 0.95));
assert.ok(b.spill[1] > b.spill[0] + 0.04 && b.spill[2] > b.spill[0] + 0.08);
