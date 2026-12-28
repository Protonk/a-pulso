// Run with Node >= 22.7 or Deno. The test imports the browser's actual solver.
import assert from 'node:assert/strict';
import { advance, DT, DX, firstLane, G, NX, NY, Pool, rimCell } from '../../site/freeboard/fluid.js';
import { COLS, World } from '../../site/freeboard/runoff.js';
import { CREST, L, REST, W } from '../../site/freeboard/dimensions.js';
import { random } from '../../site/freeboard/model.js';
import { surface } from '../../site/freeboard/view.js';
import { waterfall } from '../../site/freeboard/sheets.js';

const ticks = (p, n) => {
  for (let i = 0; i < n; i++) {
    p.step();
  }
};
const near = (a, b, eps = 1e-9) => assert.ok(Math.abs(a - b) < eps, `${a} vs ${b}`);
let worst = 0;
function inventory(p) {
  const state = p.inspect();
  const { mass, escaped, air, ground, coping, error, low, cfl } = state;
  near(mass + escaped, L * W * REST);
  near(air + ground + coping, escaped);
  assert.ok(low > 0 && cfl <= 0.76000001);
  assert.ok(p.hand.impulse <= 6.5 && p.hand.supplied <= 3.3);
  worst = Math.max(worst, Math.abs(error));
  return state;
}

const resting = new World();
resting.hand.feed(0, 4, 3, true);
resting.hand.feed(5, 4, 3);
ticks(resting, 1200);
assert.equal(inventory(resting).energy, 0);
assert.equal(resting.escaped, 0);

// A centred gradient sees zero in the interior of alternating rows.
// The mobile part must spread without losing the pinned film or mass.
const ground = new World().runoff.ground;
ground.wet = true;
for (let y = 50; y <= 60; y++) {
  for (let x = 150; x <= 160; x++) {
    ground.h[y * COLS + x] = y % 2 ? 0.004 : 0.001;
  }
}
const thin = 48 * COLS + 152, deep = 55 * COLS + 155;
ground.h[thin] = 0.00024;
const stored = ground.volume;
ground.advance(DT);
near(ground.volume, stored, 1e-14);
assert.equal(ground.h[thin], 0.00024);
assert.ok(ground.h[deep] < 0.004 && ground.h[deep + COLS] > 0.001);
assert.ok(ground.h[deep] > ground.h[deep + COLS]);

// Send a low, nearly one-dimensional Gaussian pulse into each wall.
// At the same probe the returned peak must be moving inward.
for (let side = 0; side < 4; side++) {
  const p = new Pool(), m = side % 2 ? p.mx : p.my, sign = side === 0 || side === 3 ? -1 : 1;
  for (let j = 0; j < NY; j++) {
    for (let i = 0; i < NX; i++) {
      const k = i + NX * j;
      const dist = ([j, NX - 1 - i, NY - 1 - j, i][side] + 0.5) * DX;
      const wave = 0.08 * Math.exp(-((dist - 1.5) ** 2) / 0.12);
      p.h[k] += wave;
      m[k] = sign * wave * Math.sqrt(G * REST);
    }
  }
  const k = [24 * NX + 96, 48 * NX + 167, 71 * NX + 96, 48 * NX + 24][side];
  const before = p.inspect();
  assert.ok(m[k] * sign > 0.15);
  ticks(p, 96);
  assert.ok(m[k] * sign < -0.14 && p.h[k] > REST + 0.045);
  assert.equal(p.escaped, 0);
  near(p.inspect().mass, before.mass);
  assert.ok(p.inspect().energy < before.energy);
}

// Lane 30 lies over ground bin 55 along each wall. Keep the four expected
// faces and landing bins independent of the solver's perimeter indexing.
for (
  const [side, i, j, face, col, row] of [
    [0, 30, 0, 30, 55, 32],
    [1, 191, 30, 222, 147, 55],
    [2, 30, 95, 318, 55, 97],
    [3, 0, 30, 510, 32, 55],
  ]
) {
  const pool = new World();
  const cell = j * NX + i;
  assert.equal(rimCell(side, 30), cell);
  pool.h[cell] = 1.51;
  pool.overtop(DT);
  assert.ok(pool.boundary[face] > 0);
  assert.equal(pool.runoff.count, 1);
  const landings = [];
  pool.runoff.advance(240, {
    arrive(packet, bin) {
      landings.push([packet, bin % COLS, Math.floor(bin / COLS)]);
    },
  });
  assert.deepEqual(landings, [[face, col, row]]);
}

// Corner cell, both outgoing faces. Compare with the same closed basin.
function corner(p) {
  p.hand.feed(0, 6.8, 1.8, true);
  p.hand.feed(0.45, 9.5, 4.5);
  ticks(p, 72);
  const k = NX * NY - 1 - 14 * NX - 14;
  assert.ok(p.mx[k] > 0.4 && p.my[k] > 0.4);
  ticks(p, 24);
  const height = p.h[NX * NY - 1], flux = p.flux;
  near(p.boundary[firstLane(1) + NY - 1], p.boundary[firstLane(2) + NX - 1]);
  ticks(p, 24);
  assert.ok(p.mx[k] < -0.2 && p.my[k] < -0.2);
  inventory(p);
  return { height, flux };
}
const closed = new World(Infinity), oblique = new World();
const sealed = corner(closed), open = corner(oblique);
assert.ok(open.flux > 0 && open.height < sealed.height);
assert.equal(closed.escaped, 0);
assert.ok(oblique.escaped > 0.01 && oblique.inspect().mass < closed.inspect().mass);
assert.ok(oblique.inspect().energy < closed.inspect().energy);

function stroke(p, t, reverse = false, segments = 1, held = false) {
  for (let j = 0; j <= segments; j++) {
    const f = j / segments;
    p.hand.feed(t + 0.32 * f, 5, reverse ? 1 + 3 * f : 4 - 3 * f, !held && j === 0);
  }
}
for (const reverse of [false, true]) {
  const p = new World();
  stroke(p, 0, reverse);
  ticks(p, 720);
  assert.equal(inventory(p).escaped, 0);
}

const sheets = waterfall(), mesh = surface();
function checkEdges(p) {
  const data = mesh(p.time, p), faces = new Set();
  for (let i = 0; i < data.length; i += 7) {
    const x = data[i], y = data[i + 1];
    if (x !== 0 && y !== 0 && x !== L && y !== W) {
      continue;
    }
    const u = x === 0 || x === L ? y : x;
    if (Math.abs(u / DX % 1 - 0.5) > 0.001) {
      continue;
    }
    near(data[i + 2], p.height(x, y), 1e-5);
    faces.add(x + ',' + y);
  }
  assert.equal(faces.size, 2 * (NX + NY));
}
function pair(delay, { hz = 60, segments = 1, held = false } = {}) {
  const p = new World();
  stroke(p, 0, false, segments);
  stroke(p, delay, true, segments, held);
  let elapsed = 0, peak = 0;
  function step() {
    p.step();
    for (let k = 0; k < p.h.length; k++) {
      peak = Math.max(peak, p.h[k]);
    }
    if (p.tick % 24 === 0) {
      inventory(p);
    }
    if (delay === 1.35) {
      if (p.flux > 0) {
        checkEdges(p);
      }
      if (p.tick === 216) {
        assert.ok(p.my[80 * NX + 96] > 0.35);
      }
      if (p.tick === 264) {
        assert.ok(p.runoff.inventory(p.time).coping > 0.006);
      }
      if (p.tick === 288) {
        assert.ok(p.my[80 * NX + 96] < -0.45);
      }
      if (p.tick === 336) {
        assert.ok(p.runoff.inventory(p.time).air > 0.007);
        const geometry = sheets(p);
        assert.ok(geometry.length > 500 && geometry.every(Number.isFinite));
      }
    }
  }
  for (let frame = 0; frame < hz * 3.5; frame++) {
    elapsed = advance(elapsed, 1 / hz, step);
  }
  assert.equal(p.tick, 420);
  return { delay, peak: peak - REST, litres: p.escaped * 1000, energy: inventory(p).energy };
}
const sweep = Array.from({ length: 18 }, (_, i) => pair((35 + 10 * i) / 100));
console.log('Delay (s)    Peak (cm)    Spill (L)  at 3.5 s');
for (const { delay, peak, litres } of sweep) {
  console.log(
    delay.toFixed(2).padStart(6),
    (100 * peak).toFixed(1).padStart(12),
    litres.toFixed(3).padStart(12),
    ' ',
    '▮'.repeat(Math.round(litres * 2)),
  );
}
for (const { delay, litres } of sweep) {
  const held = pair(delay, { held: true });
  // Explicit stationary samples at the reversal can change one tick.
  near(held.litres, litres, 0.15);
  if (delay === 0.75 || delay === 1.75) {
    assert.equal(held.litres, 0);
  }
}
const atDelay = (delay) => sweep.find((run) => run.delay === delay);
const hit = atDelay(1.35);
near(hit.litres, 8.618, 0.0005);
assert.ok(hit.peak > CREST - REST);
assert.equal(atDelay(0.75).litres, 0);
assert.equal(atDelay(1.75).litres, 0);
const dryEnergy = [0.75, 1.75].map((delay) => atDelay(delay).energy);
assert.deepEqual(dryEnergy.map((energy) => energy.toFixed(3)), ['0.826', '1.524']);
console.log('Energy readings for the two dry trials at 3.5 s', dryEnergy);
for (const delay of [0.75, 1.35, 1.75]) {
  const p = new World();
  stroke(p, 0);
  stroke(p, delay, true);
  ticks(p, 1200);
  const state = inventory(p);
  if (delay === 1.35) {
    // All water that crossed the wall must have reached the ground.
    near(state.ground, state.escaped);
    near(state.ground * 1000, hit.litres);
    assert.equal(state.air + state.coping, 0);
  } else {
    assert.equal(state.escaped, 0);
  }
  console.log(delay, 's delay, litres after 10 s', (1000 * state.escaped).toFixed(3));
}
for (const hz of [30, 90, 144]) {
  assert.deepEqual(pair(1.35, { hz }), hit);
}
for (const n of [8, 38, 300]) {
  const other = pair(1.35, { segments: n });
  near(other.litres, hit.litres);
  near(other.energy, hit.energy);
}

const end = new World();
const initial = end.runoff.ground.ring.x;
end.hand.feed(0, 7.5, 3.7, true);
end.hand.feed(0.36, 9.9, 3.7);
ticks(end, 90);
assert.equal(end.runoff.ground.ring.x, initial);
ticks(end, 510);
assert.ok(end.runoff.ground.ring.x > initial + 0.25);
assert.ok(inventory(end).ground > 0.009);
assert.ok(end.runoff.ground.h.every((d, k) => d >= 0 && (!end.runoff.ground.solid[k] || d === 0)));

// A resting hand contributes no work. The third lap still drives a current.
const stirred = new Pool();
for (let i = 0; i <= 360; i++) {
  const a = i * Math.PI / 60;
  stirred.hand.feed(i / 120, 5 + Math.cos(a), 2.5 + Math.sin(a), i === 0);
}
ticks(stirred, 240);
const twice = stirred.hand.totalImpulse;
ticks(stirred, 120);
assert.ok(stirred.hand.totalImpulse - twice > 2);
const used = stirred.hand.totalImpulse;
ticks(stirred, 120);
assert.equal(stirred.hand.totalImpulse, used);
assert.equal(stirred.hand.impulse, 0);

// A long straight stroke stays within the single-sweep limits.
const straight = new Pool();
straight.hand.feed(0, 1, 2.5, true);
straight.hand.feed(1, 9, 2.5);
ticks(straight, 120);
assert.ok(straight.hand.totalImpulse <= 6.5 && straight.hand.totalSupplied <= 3.3);

// Keep a wake under the hand at the very end of a fast eight-metre drag.
const fast = new Pool();
for (let i = 0; i <= 48; i++) {
  fast.hand.feed(0.1 + i / 60, 1 + i / 6, 2.5, i === 0);
}
ticks(fast, 108);
let lift = 0, speed = 0;
for (let k = 0; k < fast.h.length; k++) {
  if (Math.abs((k % NX + 0.5) * DX - 9) > 0.44) {
    continue;
  }
  lift = Math.max(lift, fast.h[k] - REST);
  speed = Math.max(speed, fast.mx[k] / fast.h[k]);
}
assert.ok(lift > 0.01 && speed > 0.15);
assert.ok(fast.hand.totalImpulse <= 6.5 && fast.hand.totalSupplied <= 3.3);

for (const fullForce of [false, true]) {
  const stress = new World(), rand = random(91827);
  for (let i = 0; i < 220; i++) {
    const t = i * 0.145;
    stress.hand.feed(t, rand() * L, rand() * W, true);
    stress.hand.feed(t + 0.125, rand() > 0.5 ? L : 0, rand() > 0.5 ? W : 0);
  }
  let low = REST, high = REST;
  for (let i = 0; i < 4000; i++) {
    // Also stress the underlying solver with a fresh full-strength reserve
    // every 150 ms, far beyond what the page permits.
    if (fullForce && i % 18 === 0) {
      stress.hand.impulse = stress.hand.supplied = 0;
    }
    stress.step();
    const state = inventory(stress);
    low = Math.min(low, state.low);
    high = Math.max(high, state.high);
  }
  if (fullForce) {
    assert.ok(stress.escaped > 1);
  } else {
    assert.ok(stress.escaped > 0 && stress.hand.totalImpulse > 150);
    assert.ok(stress.hand.totalImpulse <= 6.5 + 12 * stress.time);
    assert.ok(stress.hand.totalSupplied <= 3.3 * (1 + 12 * stress.time / 6.5));
  }
  console.log(
    fullForce ? 'Forced maximum' : 'Shared reserve',
    '220 strokes, depths',
    low.toFixed(3),
    'to',
    high.toFixed(3),
    'm,',
    stress.escaped.toFixed(3),
    'm³ lost from pool',
  );
}
console.log('Checks passed. Largest inventory error', worst.toExponential(3), 'm³');
