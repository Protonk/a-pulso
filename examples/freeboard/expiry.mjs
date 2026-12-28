// node examples/freeboard/expiry.mjs
// One reading of the rim when the first packet resolves a sign. Later
// compare that snapshot with each dated report and its own arrival.
import assert from 'node:assert/strict';
import { surfaceVelocity } from '../../site/motion.js';
import { L, W } from '../../site/freeboard/dimensions.js';
import { DX, firstLane, NX, NY } from '../../site/freeboard/fluid.js';
import { LANES, lengthOf, World } from '../../site/freeboard/runoff.js';
import { watchSpill } from '../../site/freeboard/spill.js';
import { surface } from '../../site/freeboard/view.js';

// Water.Surface.sign. Both meters have 1 mm/s spacing. Allow separately
// for the Float32 vertex buffer and for arithmetic on the mean.
const round = (x) => Math.round(1000 * x) / 1000;
const dm = 0.0005 + 1e-12, dv = 0.0005 + 2e-7;
function sign(M, V) {
  if (V - dv > surfaceVelocity(M + dm, 0)) {
    return 1;
  }
  if (V + dv < surfaceVelocity(M - dm, 0)) {
    return -1;
  }
  // The meter leaves the sign undecided.
  return 0;
}

// Each wall fan has a vertex at every face centre. Take the tangential
// component sent to WebGL, before interpolation, shading and projection.
function rim(p, data) {
  const signs = new Int8Array(LANES), visited = new Set();
  for (let f = 0; f < data.length; f += 7) {
    const x = data[f], y = data[f + 1];
    const side = y === 0 ? 0 : x === L ? 1 : y === W ? 2 : x === 0 ? 3 : -1;
    if (side < 0) {
      continue;
    }
    const j = (side % 2 ? y : x) / DX - 0.5, lane = Math.round(j);
    if (Math.abs(j - lane) > 1e-4 || lane === 0 || lane === lengthOf(side) - 1) {
      continue;
    }
    const id = firstLane(side) + lane;
    if (visited.has(id)) {
      continue;
    }
    visited.add(id);
    const k = [lane, (lane + 1) * NX - 1, (NY - 1) * NX + lane, lane * NX][side];
    const m = (side % 2 ? p.my : p.mx)[k] / p.h[k];
    const M = round(m), V = round(data[f + 4 + side % 2]);
    signs[id] = sign(M, V);

    // Audit only. The reader above never gets a layer contrast.
    const s = (side % 2 ? p.sy : p.sx)[k] / p.h[k];
    assert.ok(Math.abs(m - M) <= dm && Math.abs(surfaceVelocity(m, s) - V) <= dv);
    if (signs[id]) {
      assert.equal(signs[id], Math.sign(s));
    }
  }
  assert.equal(visited.size, LANES - 8);
  return { tick: p.tick, signs };
}

function trial(x, to, delay) {
  const p = new World(), mesh = surface(), rows = [];
  let first, current;
  const stop = watchSpill(p, ({ record, low, high, asOfTick, receivedTick }) => {
    const then = low > 0 ? 1 : high < 0 ? -1 : 0;
    if (!then) {
      return;
    }
    if (current?.tick !== p.tick) {
      current = rim(p, mesh(p.time, p));
    }
    first ??= current;
    const { side, lane } = record, id = firstLane(side) + lane;
    assert.ok(asOfTick < first.tick && first.tick <= receivedTick && receivedTick === current.tick);
    rows.push({
      side,
      lane,
      asOfTick,
      then,
      photoTick: first.tick,
      photo: first.signs[id],
      receivedTick,
      now: current.signs[id],
    });
  });
  p.hand.feed(0, x, 4, true);
  p.hand.feed(0.32, to, 1);
  p.hand.feed(delay, to, 1, true);
  p.hand.feed(delay + 0.32, x, 4);
  for (let i = 0; i < 600; i++) {
    p.step();
  }
  stop();
  assert.equal(p.runoff.count, 0);
  const compare = (key) => [-1, 1, 0].map((match) => rows.filter((r) => r[key] * r.then === match).length);
  console.log(
    'Tick',
    first.tick,
    'opposite, same, undecided. Snapshot',
    compare('photo'),
    'individual arrivals',
    compare('now'),
  );
  return { rows, photo: compare('photo'), now: compare('now') };
}

const diagonal = trial(3, 4, 0.95);
assert.deepEqual(diagonal.photo, [20, 0, 0]);
assert.deepEqual(diagonal.now, [20, 0, 0]);

// Bring the hand back 10 ms earlier. One sign changes back before its packet lands.
const earlier = trial(3, 4, 0.94);
assert.deepEqual(earlier.photo, [14, 0, 0]);
assert.deepEqual(earlier.now, [13, 1, 0]);
const sample = earlier.rows.find((r) => r.side === 3 && r.lane === 88 && r.asOfTick === 276);
assert.deepEqual(sample, {
  side: 3,
  lane: 88,
  asOfTick: 276,
  then: 1,
  photoTick: 384,
  photo: -1,
  receivedTick: 465,
  now: 1,
});
console.log('A return', sample);
const straight = trial(5, 5, 1.35);
assert.equal(straight.photo[0], 0);
assert.deepEqual(straight.now, [0, 222, 6]);
