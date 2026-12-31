import assert from 'node:assert/strict';
import { firstLane, NX, NY, Pool, rimCell } from '../site/freeboard/fluid.js';
import { doseAt } from './dose.js';
import { discharge, transport } from './dye.js';
import { observeSweeps } from './transfers.js';

// Two consecutive strokes toward the far wall on separate contact slots.
function first(hand) {
  hand.feed(0, 5, 2.25, true, 1);
  hand.feed(0.15, 5, 1.05, false, 1);
}

function second(hand) {
  hand.feed(0.15, 5, 0.85, true, 0);
  hand.feed(0.25, 5, 0.08, false, 0);
}

// Preserve each successful addition in order, including multiple visits
// to a cell within one tick. Subtracting the fields afterwards can round.
function record(hand, tape) {
  const charge = hand.charge.bind(hand);
  hand.charge = (pool, k, nx, ny, v, norm, dv) => {
    if (!charge(pool, k, nx, ny, v, norm, dv)) {
      return false;
    }
    const d = pool.h[k] * dv;
    const pushes = tape[pool.tick] ??= [];
    pushes.push([k, d * nx, d * ny, hand.tilt * d * nx, hand.tilt * d * ny]);
    return true;
  };
}

const inCup = (face) => face >= 93 && face <= 98;

function mark(hz, y) {
  const dye = new Float64Array(2 * NX * NY);
  const drop = doseAt({ x: 5, y, radius: 0.06, layer: 'upper', tick: 0, mg: 1 }, hz);
  assert.equal(drop(dye, 0).delivered, 1);
  return { dye, mg: 0 };
}

function trial(hz, { gestures = [], markers = [], tape, replay = [] }) {
  const pool = new Pool(1.46, 1 / hz);
  for (const stroke of gestures) {
    stroke(pool.hand);
  }
  if (tape) {
    record(pool.hand, tape);
  }

  let ml = 0, pairs = 0;
  const sends = [];
  pool.out = (side, lane, volume) => {
    const face = firstLane(side) + lane, cell = rimCell(side, lane);
    if (inCup(face)) {
      ml += volume * 1e6;
    }
    sends.push({ face, cell, volume, depth: pool.h[cell] });
  };
  const scratch = new Float64Array(2 * NX * NY);
  const observer = markers.length
    ? observeSweeps((s) => {
      for (const marker of markers) {
        transport(marker.dye, s, scratch);
      }
    })
    : {};
  observer.afterSpill = () => {
    pairs++;
    for (const marker of markers) {
      const { recovered } = discharge(marker.dye, sends);
      for (const [i, send] of sends.entries()) {
        if (inCup(send.face)) {
          marker.mg += recovered[i];
        }
      }
    }
    sends.length = 0;
  };
  while (pool.tick < hz / 3) {
    for (const [k, mx, my, sx, sy] of replay[pool.tick] ?? []) {
      pool.mx[k] += mx;
      pool.my[k] += my;
      pool.sx[k] += sx;
      pool.sy[k] += sy;
    }
    pool.step(observer);
    assert.ok(!pool.hand.clipped);
  }
  return { pool, ml, pairs };
}

// Far lanes 93–98 through one third of a second. Each row gives the
// clock rate, millilitres in the cup and mg from the wall patch.
const cases = [
  [120, 87.319, 0.00303501],
  [240, 67.144, 0.00233681],
  [480, 56.145, 0.00195864],
];
for (const [hz, ml, mg] of cases) {
  Deno.test(`a spill requiring both gestures carries almost none of the first mark at ${hz} Hz`, () => {
    const origin = mark(hz, 2.25), wall = mark(hz, 0.08), tape = [];
    const both = trial(hz, { gestures: [first, second], markers: [origin, wall], tape });
    assert.equal(Number(both.ml.toFixed(3)), ml);
    assert.equal(Number(wall.mg.toFixed(8)), mg);
    if (hz === 120) {
      // The nearest marked row is 42. Each accepted pair moves at most one row.
      assert.equal(both.pairs, 40);
      assert.equal(origin.mg, 0);
    } else {
      assert.ok(origin.mg > 0 && origin.mg < 1e-25);
    }
    for (const gestures of [[first], [second], []]) {
      assert.equal(trial(hz, { gestures }).ml, 0);
    }

    const intact = trial(hz, { replay: tape });
    assert.equal(intact.ml, both.ml);
    for (const key of ['h', 'mx', 'my', 'sx', 'sy', 'escaped']) {
      assert.deepEqual(intact.pool[key], both.pool[key]);
    }
    const later = tape.map((pushes, tick) => tick / hz < 0.15 ? [] : pushes);
    assert.ok(later.some((pushes) => pushes.length > 0));
    assert.equal(trial(hz, { replay: later }).ml, 0);
  });
}
