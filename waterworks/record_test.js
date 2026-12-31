import assert from 'node:assert/strict';
import { test } from 'node:test';
import { DT, DX, IMPULSE_LIMIT, Pool } from '../site/freeboard/fluid.js';
import { makeHoop } from '../site/freeboard/hoop.js';
import { applyPush, matches, observeHand, recordFilm } from '../site/waterworks/record.js';

function sameWater(a, b) {
  for (const key of ['h', 'mx', 'my', 'sx', 'sy']) {
    assert.deepEqual(a[key], b[key], key);
  }
}

function close(actual, expected) {
  assert.ok(Math.abs(actual - expected) < 1e-9, `${actual} vs ${expected}`);
}

test('record successful additions in contact order, including repeated visits', () => {
  const pool = new Pool(), { hand } = pool, names = [], cells = [];
  let work = 0;
  observeHand(hand, (contact, cell, change) => {
    names.push(contact);
    cells.push(cell);
    work += change;
  });
  hand.feed(0, 3, 2, true);
  hand.feed(DT, 3.15, 2);
  hand.feed(0, 7, 2, true, 1);
  hand.feed(DT, 7, 2, 'tap', 1);
  hand.apply(pool, DT);
  assert.deepEqual([...new Set(names)], ['hand', 'hand2']);
  assert.ok(names.lastIndexOf('hand') < names.indexOf('hand2'));
  assert.ok(new Set(cells.map(([k]) => k)).size < cells.length);
  const replay = new Pool();
  assert.equal(applyPush(replay, { cells }), work);
  close(work, hand.work);
  sameWater(pool, replay);

  // The same impulse on a different current has a different energy cost.
  const receiver = new Pool();
  receiver.mx.fill(-0.3);
  const before = receiver.inspect().energy, received = applyPush(receiver, { cells });
  assert.ok(received < 0 && work > 0);
  close(received, receiver.inspect().energy - before);
  const count = cells.length;
  hand.impulse = IMPULSE_LIMIT;
  assert.equal(hand.charge(pool, 0, 1, 0, 0, 1, 0.01), false);
  assert.equal(cells.length, count);
});

test('the intact film reproduces every tick of the ordinary moving trial', () => {
  const film = recordFilm(), live = new Pool(), replay = new Pool();
  const hoop = makeHoop({ x: 7.9, y: 2.9, inertia: 1.6 });
  live.hand.feed(0, 6.8, 1.8, true);
  live.hand.feed(0.45, 9.5, 4.5);
  live.hand.feed(0.7, 9.5, 4.5, true);
  live.hand.feed(0.95, 8.1, 4.7);
  assert.equal(film.frames.length, 180);
  assert.equal(film.escaped[0], 0);
  let work = 0;
  for (const [tick, frame] of film.frames.entries()) {
    const contacts = [];
    if (tick === 90) {
      hoop.free();
    }
    if (tick >= 60) {
      hoop.couple(live);
      contacts.push('hoop');
      assert.equal(frame[0].load, hoop.read().load);
      assert.equal(frame[0].mode, hoop.read().mode);
    }
    if (tick < 54 || (tick >= 84 && tick < 114)) {
      contacts.push('hand');
    }
    assert.deepEqual(frame.map((p) => p.contact), contacts);
    for (const push of frame) {
      assert.equal(push.tick, tick);
      assert.equal(applyPush(replay, push), push.work);
      work += push.work;
      const impulse = push.cells.reduce((sum, [, x, y]) => sum + DX * DX * Math.hypot(x, y), 0);
      assert.equal(impulse, push.impulse);
    }
    live.step();
    replay.step();
    sameWater(live, replay);
    assert.equal(live.escaped, film.escaped[tick + 1]);
    assert.equal(replay.escaped, live.escaped);
    close(work, live.hand.work + hoop.read().waterWork);
  }
  assert.ok(film.frames[84][1].work < 0);
  close(live.escaped * 1000, 2.810514110);
});

// Cumulative litres at 1.50 s, first keeping later pushes, then letting
// the motor and the hand respond to the altered water.
const cases = [
  [1, 3.476633445, 3.105398612],
  [2, 4.270313435, 3.534750407],
  [30, 10.620432493, 10.613273505],
];

test('after the cut the live and recorded continuations share water until tick 85 begins', () => {
  const film = recordFilm();
  for (const [skip, recorded, responding] of cases) {
    const live = recordFilm({ skip });
    assert.ok(matches(film, live));
    const fixed = film.frames[85][0], fresh = live.frames[85][0];
    assert.equal(fixed.omega, fresh.omega);
    close(fixed.load, 14.333393899);
    close(fresh.load, 14.347751577);
    const edited = new Pool(), replay = new Pool();
    for (const [tick, frame] of film.frames.entries()) {
      const silent = tick >= 84 && tick < 84 + skip;
      if (silent) {
        assert.deepEqual(live.frames[tick].map((p) => p.contact), ['hoop']);
      }
      for (const push of frame) {
        if (!silent || push.contact !== 'hand') {
          applyPush(edited, push);
        }
      }
      for (const push of live.frames[tick]) {
        assert.equal(applyPush(replay, push), push.work);
      }
      if (skip === 2 && tick === 85) {
        // The hand has yet to return. Only the hoop can differ here.
        assert.deepEqual(edited.h, replay.h);
        for (const key of ['mx', 'my', 'sx', 'sy']) {
          assert.equal(edited[key].filter((x, i) => x !== replay[key][i]).length, 531);
        }
      }
      edited.step();
      replay.step();
      assert.equal(replay.escaped, live.escaped[tick + 1]);
      if (edited.tick === 85) {
        sameWater(edited, live.choice);
        assert.equal(live.escaped[85], edited.escaped);
        assert.notEqual(film.escaped[85], edited.escaped);
      }
      if (skip > 1 && edited.tick === 84 + skip) {
        const mm = edited.h.reduce((d, h, k) => Math.max(d, Math.abs(h - replay.h[k])), 0) * 1000;
        assert.equal(mm.toFixed(skip === 2 ? 4 : 3), skip === 2 ? '0.0763' : '20.309');
      }
    }
    close(edited.escaped * 1000, recorded);
    close(live.escaped[180] * 1000, responding);
    // A single altered field, face send or addition invalidates the choice.
    if (skip === 1) {
      live.choice.h[0] += 1e-8;
    } else if (skip === 2) {
      live.choice.exits[4] *= 2;
    } else {
      live.frames[84][0].cells.reverse();
    }
    assert.equal(matches(film, live), false);
  }
  assert.equal(matches(film, film), false);
  for (const skip of [-1, 0.5, 31]) {
    assert.throws(() => recordFilm({ skip }), RangeError);
  }
});
