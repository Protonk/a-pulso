// node examples/freeboard/outlet.mjs   (add --refine for 480 and 960 Hz)
// Compare live two-layer pools. Only the head used at a wet face changes.
import assert from 'node:assert/strict';
import { DT, makeHoop, OutletPool, Pool } from '../../site/freeboard/toys.js';
import {
  DX,
  firstLane,
  G,
  isEndWall,
  lengthOf,
  NX,
  NY,
  outward,
  rimCell,
} from '../../site/freeboard/fluid.js';
import { CREST, REST } from '../../site/freeboard/dimensions.js';

const { abs, floor, max, min, sqrt } = Math;
const area = DX * DX;
const near = (x, y, eps = 2e-12) => assert.ok(abs(x - y) < eps, `${x} versus ${y}`);
const discharge = (head) => sqrt(8 * G / 27 * head ** 3);

function energy({ h, mx, my, sx, sy }, k) {
  return area / 2 * ((mx[k] ** 2 + my[k] ** 2 + sx[k] ** 2 + sy[k] ** 2) / h[k] + G * (h[k] - REST) ** 2);
}

// Each send precedes the update, including both sends at a corner.
// Reconstruct the two layer momenta from the departing vectors, then
// check them after this outlet step, before the bed can act.
function watch(pool) {
  const cells = new Map();
  const audit = { volume: 0, work: 0, corners: 0, capped: 0 };
  pool.out = (side, lane, volume, u, v, head) => {
    const k = rimCell(side, lane), h = pool.h[k];
    const faces = lane === 0 || lane === lengthOf(side) - 1 ? 2 : 1;
    const q = discharge(head), excess = h - pool.crest;
    assert.ok(head > 0 && u > 0);
    near(head + (pool instanceof OutletPool ? q / sqrt(G * h) : 0), excess);
    near(u ** 2, 2 * G * head / 3);
    const request = pool.dt / DX * q, cap = min(excess, h / 2) / faces;
    near(volume / area, min(request, cap));
    if (request > cap) {
      audit.capped++;
    }
    const end = isEndWall(side), normal = outward(side) * u;
    const mx = pool.mx[k], my = pool.my[k], sx = pool.sx[k], sy = pool.sy[k];
    near(v, (end ? my + sy : mx + sx) / h);
    const before = energy(pool, k);
    const c = cells.get(k) ?? { h, mx, my, sx, sy, faces, before, lost: 0, px: 0, py: 0 };
    c.faces--;
    c.lost += volume / area;
    c.px += volume / area * (end ? normal : v);
    c.py += volume / area * (end ? v : normal);
    cells.set(k, c);
    audit.volume += volume;
  };
  audit.afterSpill = (p) => {
    for (const [k, c] of cells) {
      assert.equal(c.faces, 0);
      assert.ok(c.lost > 0 && c.lost <= c.h / 2 + 1e-14);
      near(p.h[k], c.h - c.lost);
      for (const [m, s, away] of [['mx', 'sx', c.px], ['my', 'sy', c.py]]) {
        const upper = (c[m] + c[s]) / 2, lower = (c[m] - c[s]) / 2;
        const transfer = lower * c.lost / c.h;
        near((p[m][k] + p[s][k]) / 2, upper - away + transfer);
        near((p[m][k] - p[s][k]) / 2, lower - transfer);
      }
      audit.work += energy(p, k) - c.before;
    }
    cells.clear();
  };
  return audit;
}

// Independent local control for one uniform layer, holding the incident
// invariant 2√(gh) fixed. Solve for depth at the outlet by bracketing it.
function uniform(h) {
  let lo = CREST, hi = h;
  for (let i = 0; i < 54; i++) {
    const w = (lo + hi) / 2;
    if (2 * sqrt(G * w) + discharge(w - CREST) / w < 2 * sqrt(G * h)) {
      lo = w;
    } else {
      hi = w;
    }
  }
  return discharge((lo + hi) / 2 - CREST);
}

const still = new OutletPool();
still.h.fill(CREST);
still.step();
assert.equal(still.escaped, 0);
assert.equal(still.inspect().low, CREST);

// Equal depths, opposite shear in both directions. The face rule sees
// the same excess. The ejected vectors and the two refills differ.
function face(Model, h) {
  const p = new Model(), audit = watch(p);
  for (const sign of [-1, 1]) {
    const k = 30 + sign;
    p.h[k] = h;
    p.mx[k] = 0.1 * h;
    p.my[k] = -0.2 * h;
    p.sx[k] = 0.4 * sign * h;
    p.sy[k] = 0.3 * sign * h;
  }
  p.overtop(DT);
  audit.afterSpill(p);
  assert.equal(p.boundary[29], p.boundary[31]);
  assert.ok(p.mx[29] > p.mx[31]);
  near(p.my[29], p.my[31]);
  return p.boundary[29] / DX;
}

let ratio = Infinity;
for (const above of [0.2, 0.02, 0.002]) {
  const h = CREST + above, direct = face(Pool, h), corrected = face(OutletPool, h), reference = uniform(h);
  const relative = (corrected - reference) / (direct - corrected);
  assert.ok(reference < corrected && corrected < direct && relative < ratio);
  ratio = relative;
  console.log(
    'Excess (m), direct, corrected and uniform discharge (m²/s)',
    above,
    direct,
    corrected,
    reference,
  );
}

// Force the safety cap in an isolated corner. This is an outlet call
// alone, outside the time step chosen for a wave at this depth.
const corner = new OutletPool(), limited = watch(corner);
corner.h[0] = 10;
corner.overtop(DT);
limited.afterSpill(corner);
assert.equal(limited.capped, 2);
near(corner.h[0], 5);
near(corner.escaped, 5 * area);

const x = 7.9, y = 2.9, inertia = 1.6;
const right = firstLane(1) + NY - 1, nearWall = firstLane(2) + NX - 1;
function moment(p) {
  let sum = 0;
  for (let k = 0; k < p.h.length; k++) {
    sum += ((k % NX + 0.5) * DX - x) * p.my[k] - ((floor(k / NX) + 0.5) * DX - y) * p.mx[k];
  }
  return area * sum;
}

// The two branches have the same hand path and rotor commands. After
// the first release each feels its own water. Separate the instantaneous
// contact accounts from the later pressure impulses, discharge and mixing.
function run(Model, dt, moving) {
  const p = new Model(undefined, dt), audit = watch(p);
  p.hand.feed(0, 6.8, 1.8, true);
  p.hand.feed(0.45, 9.5, 4.5);
  const hoop = moving ? makeHoop({ x, y, inertia }) : null;
  if (moving) {
    p.hand.feed(0.7, 9.5, 4.5, true);
    p.hand.feed(0.95, 8.1, 4.7);
  }
  let beforeHand, cfl = 0, split = 0;
  const wetModes = new Set();
  audit.afterHand = () => near(p.inspect().energy - p.hand.work, beforeHand);
  const start = performance.now();
  for (let i = 0; i < 1.5 / dt; i++) {
    if (hoop && p.time >= 0.5) {
      if (p.time === 0.75) {
        hoop.free();
      }
      const before = hoop.read(), angular = moment(p), energy = p.inspect().energy;
      hoop.couple(p);
      const after = hoop.read();
      near(moment(p) - angular + inertia * (after.omega - before.omega), after.shaft * dt);
      near(p.inspect().energy - energy, after.waterWork - before.waterWork);
    }
    beforeHand = p.inspect().energy - p.hand.work;
    p.step(audit);
    if (p.dt < dt) {
      split++;
    }
    cfl = max(cfl, p.cfl);
    const { low, mass, escaped } = p.inspect();
    assert.ok(low > 0 && cfl <= 0.76 + 1e-12);
    near(mass + escaped, 56, 1e-9);
    near(audit.volume, escaped);
    near(p.boundary[right], p.boundary[nearWall]);
    if (p.boundary[right] > 0) {
      audit.corners++;
    }
    if (hoop && p.flux > 0) {
      wetModes.add(hoop.read().mode);
    }
  }
  assert.ok(audit.corners > 0 && audit.capped === 0 && audit.work < 0);
  if (hoop) {
    assert.deepEqual([...wetModes], ['powered', 'free']);
  }
  return {
    pool: Model.name,
    hz: 1 / dt,
    moving,
    litres: 1000 * p.escaped,
    outletWork: audit.work,
    handWork: p.hand.work,
    omega: hoop?.read().omega,
    split,
    cfl,
    ms: Math.round(performance.now() - start),
  };
}

const rows = [];
const ticks = process.argv.includes('--refine') ? [DT, DT / 2, DT / 4, DT / 8] : [DT, DT / 2];
for (const dt of ticks) {
  for (const moving of [false, true]) {
    const direct = run(Pool, dt, moving), corrected = run(OutletPool, dt, moving);
    assert.ok(corrected.litres > 0 && corrected.litres < direct.litres);
    if (moving) {
      assert.ok(abs(corrected.handWork - direct.handWork) > 1e-6);
      assert.ok(abs(corrected.omega - direct.omega) > 1e-6);
      assert.equal(corrected.split > 0, dt === DT);
    } else {
      assert.equal(corrected.handWork, direct.handWork);
    }
    rows.push(direct, corrected);
  }
}
console.log('Through 1.5 s. Timings include the checks.');
console.table(rows);
