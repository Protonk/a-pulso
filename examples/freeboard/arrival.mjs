// node examples/freeboard/arrival.mjs
// How long can a cell stay at rest next to moving water?
import assert from 'node:assert/strict';
import { massFlux } from '../../site/motion.js';
import { REST } from '../../site/freeboard/dimensions.js';
import { G, NX, NY } from '../../site/freeboard/fluid.js';
import { arrival, coast, DT, Pool, station } from '../../site/freeboard/toys.js';

const even = arrival(), odd = arrival(11), far = arrival(31);
for (const distance of [0, 1.5, 32]) {
  assert.throws(() => arrival(distance), RangeError);
}

// Launch independently and check all three pairs of stations in one run.
function launch(dt) {
  const pool = new Pool(undefined, dt);
  for (let i = 64; i < 128; i++) {
    pool.mx[47 * NX + i] = 0.4 * REST;
  }
  return pool;
}
const pool = launch(DT);
const neighbour = station(95, 47, 'x'), initial = neighbour.read(pool);

// With level water and my = sy = 0 the y sweep has zero mass
// flux in both layers and the pressure terms cancel. Each x sweep
// costs one column at either end. Mixing preserves row uniformity
// inside this shrinking band, which never touches the worn tile.
function checkBand(grid, sweeps) {
  const current = 47 * NX + 95;
  for (let j = 0; j < NY; j++) {
    for (let i = 64 + sweeps; i < 128 - sweeps; i++) {
      const k = j * NX + i;
      assert.equal(grid.h[k], REST);
      assert.equal(grid.my[k], 0);
      assert.equal(grid.sy[k], 0);
      assert.equal(grid.mx[k], j === 47 ? grid.mx[current] : 0);
      assert.equal(grid.sx[k], j === 47 ? grid.sx[current] : 0);
    }
  }
}

// Odd ticks sweep y first. At each resting station the outer face
// of the x sweep carries both layers left. Only the right station
// receives its neighbour's transverse momentum through that face.
function checkDonors(stage, distance) {
  for (const side of [-1, 1]) {
    const k = 48 * NX + (side < 0 ? 63 + distance : 128 - distance), outer = k + side;
    const h = stage.h[outer], m = stage.mx[outer], s = stage.sx[outer];
    const speed = Math.max(Math.sqrt(G * REST), Math.sqrt(G * h) + (Math.abs(m) + Math.abs(s)) / h);
    const mass = side * massFlux(0, side * m, speed, REST, h);
    assert.ok(mass + Math.abs(s) / 2 < 0);
    assert.ok(side * stage.my[outer] > Math.abs(stage.sy[outer]));
  }
}

function checkStations(trial, distance) {
  assert.equal(trial.pool.tick, distance + 1);
  assert.equal(trial.history.length, distance + 2);
  if (pool.tick > trial.pool.tick) {
    return;
  }
  const row = trial.history[pool.tick];
  const i = 63 + distance;
  assert.equal(row.tick, pool.tick);
  assert.equal(row.neighbour, station(i, 47, 'x').read(pool).m);
  assert.equal(row.leftX, station(i, 48, 'x').read(pool).m);
  assert.equal(row.left, station(i, 48).read(pool).m);
  assert.equal(row.right, station(128 - distance, 48).read(pool).m);
  assert.equal(row.middle, station(95, 48).read(pool).m);
}

for (let tick = 0; tick <= 32; tick++) {
  if (tick) {
    pool.step({
      afterHand(p) {
        checkBand(p, tick - 1);
      },
      afterTransport(p, dt) {
        assert.equal(dt, DT);
        checkBand(p.stage, tick - tick % 2);
        checkBand(p, tick);
        if (tick >= 3 && tick % 2 === 1) {
          checkDonors(p.stage, tick);
          const k = 48 * NX + 63 + tick;
          assert.ok(p.h[k] < REST && p.mx[k] < 0);
          assert.equal(p.my[k], 0);
          assert.equal(p.sy[k], 0);
        }
      },
      afterSpill(p) {
        checkBand(p, tick);
      },
    });
  }
  checkBand(pool, tick);
  if (tick >= 2) {
    const left = station(63 + tick, 48).read(pool), right = station(128 - tick, 48).read(pool);
    assert.ok(tick % 2 === 1 ? left.m === 0 && left.s === 0 : left.m < 0);
    assert.ok(right.m > 0);
  }
  if (tick < 32) {
    const live = neighbour.read(pool), isolated = coast(initial, tick * DT);
    assert.ok(Math.abs(live.m - isolated.m) < 1e-14);
    assert.ok(Math.abs(live.s - isolated.s) < 1e-14);
  }
  checkStations(even, 12);
  checkStations(odd, 11);
  checkStations(far, 31);
}

const a = even.history[12], b = odd.history[11];
assert.ok(a.left < -1e-5 && a.right > 2e-6 && a.middle === 0);
assert.ok(b.leftX < 0 && b.left === 0 && b.right > 1e-10);
assert.ok(odd.history[12].left < 0);
assert.ok(far.history[32].middle < 0);
console.table([
  { distance: 11, ...b },
  { distance: 11, ...odd.history[12] },
  { distance: 12, ...a },
  { distance: 31, ...far.history[32] },
]);

// Read the momentum and depth arrays directly at the left station.
// The threshold time is the first sampled crossing, without interpolation.
const clocks = arrival.clocks(), k = 48 * NX + 75;
assert.equal(clocks.length, 4);
for (const [i, row] of clocks.entries()) {
  const frequency = 120 * 2 ** i, p = launch(1 / frequency);
  const y = [0];
  for (let tick = 1; tick <= frequency / 2; tick++) {
    p.step();
    y.push(p.my[k] / p.h[k]);
  }
  const first = y.findIndex((v) => v !== 0), threshold = y.findIndex((v) => Math.abs(v) >= 0.001);
  assert.equal(first, 12);
  assert.equal(threshold, [18, 32, 62, 120][i]);
  assert.equal(p.time, 0.5);
  assert.equal(row.dt, p.tickSeconds);
  assert.equal(row.firstTick, first);
  assert.equal(row.firstSeconds, first * p.tickSeconds);
  assert.equal(row.firstY, y[first]);
  assert.equal(row.thresholdSeconds, threshold * p.tickSeconds);
  assert.equal(row.finalY, y.at(-1));
}
console.table(clocks);
