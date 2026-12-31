import assert from 'node:assert/strict';
import { test } from 'node:test';
import { isDeepStrictEqual } from 'node:util';
import { DX, NX, NY, Pool } from '../site/freeboard/fluid.js';
import { Traces } from '../site/freeboard/traces.js';
import { branches, omission } from '../site/waterworks/edit.js';
import { applyPush, matches, recordFilm } from '../site/waterworks/record.js';
import { Replay } from '../site/waterworks/replay.js';

const film = recordFilm();
const edit = { tick: 84, contact: 'hand' };
const stroke = { ...edit, whole: true };
const near = (x, y, tolerance = 0.0005) => assert.ok(Math.abs(x - y) < tolerance, `${x} vs ${y}`);

function sameFields(a, b) {
  for (const key of ['h', 'mx', 'my', 'sx', 'sy']) {
    assert.ok(isDeepStrictEqual(a[key], b[key]), `${key} at tick ${a.tick}`);
  }
}

// Select directly from the intact recording. This control has no cache,
// never seeks, and lights its own marks after each completed tick.
function checkCorner(run, history, future, removed) {
  const pool = new Pool(), tips = new Traces();
  for (const [tick, row] of film.frames.entries()) {
    const work = [];
    for (const push of row) {
      if (tick <= 84 && history === 'A' && push.contact === 'hoop') {
        continue;
      }
      if (tick === 84 && removed && push.contact === 'hand') {
        continue;
      }
      if (tick >= 85 && future === 'detach') {
        continue;
      }
      work.push(applyPush(pool, push));
    }
    pool.step(tips);
    tips.illuminate(pool);
    if (pool.tick === 83) {
      run.seek(98); // scrub back across the edit, then advance tick by tick
    }
    run.seek(pool.tick);
    sameFields(run.pool, pool);
    assert.equal(run.pool.escaped, pool.escaped);
    assert.equal(run.escaped[pool.tick], pool.escaped);
    assert.deepEqual(run.work[tick], work);
    assert.ok(isDeepStrictEqual(run.tips.marks, tips.marks), `marks at tick ${pool.tick}`);
  }
}

test('all eight runs agree with uninterrupted playback, including after a backward seek', () => {
  let previous = [];
  for (
    const [history, future, kept, removed, delta] of [
      ['A', 'detach', 14.388, 15.939, 1550.413],
      ['A', 'record', 6.906, 7.887, 980.907],
      ['B', 'detach', 9.471, 10.910, 1438.948],
      ['B', 'record', 2.811, 3.477, 666.119],
    ]
  ) {
    const { plans } = branches(film, { ...edit, history, future });
    const runs = plans.map((plan, i) => new Replay(plan, [], previous[i]));
    runs.forEach((run, i) => checkCorner(run, history, future, i === 1));
    const [a, b] = runs.map((run) => run.escaped);
    const difference = (tick) => 1e6 * (b[tick] - a[tick]);
    near(a[180] * 1000, kept);
    near(b[180] * 1000, removed);
    near(difference(180), delta);
    if (history === 'B' && future === 'record') {
      near(difference(85), -1.394);
      near(difference(90), -4.260);
      near(difference(91), 7.072);
      assert.equal(b.findIndex((v, tick) => v > a[tick]), 91);
    }
    previous = runs;
  }
});

test('a matching preparation unlocks the responding pair before the next hoop push', () => {
  const unavailable = branches(film, edit);
  assert.equal(unavailable.responding, false);
  assert.equal(unavailable.preview, null);
  assert.throws(() => branches(film, { ...edit, future: 'respond' }), /No matching/);
  const live = recordFilm({ skip: 1 });
  assert.ok(matches(film, live));
  assert.equal(branches(film, { ...edit, history: 'A' }, live).responding, false);
  const ask = branches(film, edit, live);
  assert.equal(ask.stage, 'ask');
  assert.equal(ask.next, film.frames[85][0]);
  assert.equal(ask.limit, 85);
  near(ask.preview.recorded, 14.333394, 0.000001);
  near(ask.preview.live, 14.347752, 0.000001);
  const { plans } = branches(film, { ...edit, future: 'respond' }, live);
  const pair = plans.map((plan, i) => {
    const prepared = i === 0 ? film : live;
    const waiting = new Replay(ask.plans[i]).seek(85);
    sameFields(waiting.pool, prepared.choice);
    assert.equal(waiting.work.length, 85);
    assert.throws(() => waiting.seek(86), RangeError);
    const run = new Replay(plan, [], waiting).seek(180);
    assert.deepEqual(run.escaped, [...prepared.escaped]);
    return run.pool.escaped;
  });
  near(pair[0] * 1000, 2.811);
  near(pair[1] * 1000, 3.105);
  near((pair[1] - pair[0]) * 1e6, 294.885);
});

test('removing a whole stroke requires a hoop choice at 85 and a release choice at 114', () => {
  const live = recordFilm({ skip: 30 });
  assert.ok(matches(film, live));
  const ask = branches(film, stroke, live);
  assert.equal(ask.limit, 85);
  assert.equal(ask.stage, 'ask');
  assert.equal(ask.omitted.length, 30);
  ask.omitted.forEach((p, i) => assert.equal(p, film.frames[84 + i][1]));
  assert.throws(() => branches(film, { ...stroke, future: 'detach' }));
  assert.throws(() => branches(film, { ...stroke, finish: 'detach' }));
  const depths = [];
  for (
    const [future, atLift, detached, continued] of [
      ['record', 10.198928, 10.620462, 10.620432],
      ['respond', 10.194870, 10.613348, 10.613274],
    ]
  ) {
    const gap = { ...stroke, future };
    const lift = branches(film, gap, live);
    assert.equal(lift.stage, 'lift');
    assert.equal(lift.limit, 114);
    const source = future === 'record' ? film : live;
    for (let t = 85; t < 114; t++) {
      const row = lift.plans[1].frames[t];
      assert.equal(row.length, 1);
      assert.equal(row[0], source.frames[t][0]);
    }
    const waiting = lift.plans.map((plan) => new Replay(plan).seek(114));
    assert.throws(() => waiting[1].seek(115), RangeError);
    depths.push(waiting[1].pool.h);
    near(waiting[1].pool.escaped * 1000, atLift, 1e-6);
    for (const finish of ['continue', 'detach']) {
      const { stage, plans } = branches(film, { ...gap, finish }, live);
      assert.equal(stage, 'paired');
      for (const [i, plan] of plans.entries()) {
        const run = new Replay(plan, [], waiting[i]).seek(114);
        sameFields(run.pool, waiting[i].pool);
        run.seek(180);
        if (finish === 'detach') {
          assert.ok(run.work.slice(114).every((row) => !row.length));
        } else {
          assert.equal(plan.frames[114][0], (i === 0 ? film : source).frames[114][0]);
        }
        const litres = i === 0 ? 2.810514 : finish === 'detach' ? detached : continued;
        near(run.pool.escaped * 1000, litres, 1e-6);
      }
    }
  }
  const mm = depths[0].reduce((d, h, k) => Math.max(d, Math.abs(h - depths[1][k])), 0) * 1000;
  near(mm, 20.309);
});

test('a drop on either side of the edit is delivered once in both columns after seeking', () => {
  const doses = [
    { tick: 83, x: 182.5 * DX, y: 86.5 * DX, radius: 0.01, layer: 'upper', mg: 1 },
    { tick: 87, x: 191.5 * DX, y: 65.5 * DX, radius: 0.01, layer: 'lower', mg: 2 },
  ];
  const { plans } = branches(film, { ...edit, future: 'record' });
  const [kept, removed] = plans.map((plan) => new Replay(plan, doses));
  const before = kept.seek(84).picture();
  assert.deepEqual(removed.seek(84).picture(), before);
  for (const run of [kept, removed]) {
    const after = structuredClone(run.seek(96).picture());
    near(after.balance.remaining + after.balance.escaped, 3, 1e-12);
    assert.equal(run.seek(82).picture().balance.offered, 0);
    const first = run.seek(83).picture();
    assert.equal(first.dye[86 * NX + 182], 1);
    assert.equal(first.balance.delivered, 1);
    const second = run.seek(87).picture();
    assert.equal(second.dye[NX * NY + 65 * NX + 191], 2);
    assert.equal(second.balance.delivered, 3);
    assert.deepEqual(run.picture(), second);
    assert.deepEqual(run.seek(96).picture(), after);
  }
  assert.ok(!isDeepStrictEqual(kept.dye, removed.dye));
});

test('the opening corner dose distinguishes the recorded pair at the deadline', () => {
  const doses = [{ tick: 84, x: 9.85, y: 4.85, radius: 0.06, layer: 'upper', mg: 1 }];
  const { plans } = branches(film, { ...edit, future: 'record' });
  const original = new Replay(branches(film).plans[0]).seek(180);
  for (const [i, plan] of plans.entries()) {
    const run = new Replay(plan, doses, original).seek(84);
    assert.equal(run.picture().balance.delivered, 1);
    const { balance } = run.seek(180).picture();
    near(balance.escaped * 1000, i ? 0.717528 : 0.429243, 1e-6);
    near(balance.remaining + balance.escaped, 1, 1e-12);
    near(run.pool.escaped * 1e6, i ? 3476.633 : 2810.514);
    if (!i) {
      sameFields(run.pool, original.pool);
    }
  }
});

// The second hand shares a tick with the selected hand. Before a
// continuation is chosen the pool must contain exactly the prefix that
// would run before hand2, including any omissions from history A.
test('a second hand in the same tick waits for the choice in both histories', () => {
  const second = { tick: 84, contact: 'hand2', cells: [[0, 0.25, 0, 0, 0]] };
  const frames = film.frames.slice();
  frames[84] = [...frames[84], second];
  const both = { frames };
  for (const history of ['B', 'A']) {
    const choice = { ...edit, history };
    const ask = branches(both, choice);
    assert.equal(ask.limit, 84);
    assert.equal(ask.next, second);
    assert.equal(ask.responding, false);
    const play = branches(both, { ...choice, future: 'record' });
    const stop = branches(both, { ...choice, future: 'detach' });
    for (const [i, plan] of ask.plans.entries()) {
      const prefix = film.frames[84].slice(history === 'A' ? 1 : 0, i === 0 ? 2 : 1);
      assert.deepEqual(plan.partial.map((p) => p.contact), prefix.map((p) => p.contact));
      assert.deepEqual(stop.plans[i].frames[84], prefix);
      assert.deepEqual(play.plans[i].frames[84], [...prefix, second]);
      const run = new Replay(plan).seek(84);
      const expected = new Replay(stop.plans[i], [], run).seek(84);
      for (const push of prefix) {
        applyPush(expected.pool, push);
      }
      sameFields(run.seek(84).pool, expected.pool);
      sameFields(run.seek(83).seek(84).pool, expected.pool);
      assert.throws(() => run.seek(85), RangeError);
    }
  }
});

test('a whole stroke cannot be inferred from a truncated or ambiguous film', () => {
  const frames = film.frames.slice();
  frames[91] = [...frames[91], frames[91][1]];
  assert.throws(() => omission({ frames }, stroke));
  assert.throws(() => omission({ frames: film.frames.slice(0, 113) }, stroke));
});
