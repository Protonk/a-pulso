// Run with node examples/freeboard/station.mjs from the repository root.
import assert from 'node:assert/strict';
import { compare, DT, fork, play, Pool, station, strokes, trial } from '../../site/freeboard/toys.js';
import { NX } from '../../site/freeboard/fluid.js';
import { tilt } from '../../site/motion.js';

const near = (a, b, eps = 2e-13) => assert.ok(Math.abs(a - b) < eps, `${a} vs ${b}`);
const touches = (t) => t.events.filter((e) => e.kind === 'hand' && (e.dm || e.ds)).length;
const replay = (tape) => {
  const { initial, final, events } = JSON.parse(JSON.stringify(tape));
  const end = play(initial, events);
  near(end.m, final.m);
  near(end.s, final.s);
  near(end.G, final.G);
  assert.ok(Math.abs(end.Q - initial.G) <= end.cost + 2e-13);
  assert.ok(end.cost <= end.raw + 2e-13);
  return end;
};

const a = trial(), b = trial(strokes.B);
for (const { pool, tape } of [a, b]) {
  assert.equal(pool.escaped, 0);
  assert.equal(touches(tape), 0);
  assert.ok(replay(tape).cost > 1);
  const { final, slope } = tape;
  near(play(tape.initial, slope.events).r, slope.predicted);
  assert.ok(slope.relativeError < 0.019);
  console.log(
    'Untouched cell, h m s r, relative slope error',
    final.h,
    final.m,
    final.s,
    final.r,
    slope.relativeError,
  );
}
const k = 163 + 48 * NX, x = (p) => p.mx[k] / p.h[k];
const A = a.tape.final, B = b.tape.final;
near(A.h, B.h, 0.000001);
near(Math.hypot(x(a.pool) - x(b.pool), A.m - B.m), 0.0000146, 1e-7);
near(A.s - B.s, 0.061615, 1e-6);

const under = trial(strokes.A, { probe: station(96, 48) }).tape;
assert.ok(touches(under) > 0);
for (const e of under.events) {
  if (e.kind === 'hand') {
    near(e.ds, tilt * e.dm);
  }
}
near(under.slope.relativeError, 0.276, 0.001);
console.log('Under the hand, relative slope error', under.slope.relativeError);

console.log('Hz  radius (m)  isolated, playback, live, clock, means, contrasts, slope (mm/s)');
for (const pool of [a.pool, trial(strokes.A, { dt: DT / 2 }).pool]) {
  for (const radius of [0, 0.1, 0.5, 1, 2]) {
    const run = compare(pool, { radius });
    const { change: d, before, replay: edited, original, live, bound } = run;
    assert.equal(pool.time, 2.75);
    assert.equal(live.initial.h, original.initial.h);
    assert.equal(live.initial.m, original.initial.m);
    assert.equal(live.initial.s, -original.initial.s);
    assert.equal(run.base.escaped + run.edited.escaped, 0);
    replay(original);
    replay(live);
    near(d.playback, d.predicted);
    near(d.live - d.playback, d.clock + d.means + d.contrasts);
    assert.ok(Math.abs(before.Q - edited.Q) <= bound);
    assert.ok(before.raw < original.initial.G && edited.raw < live.initial.G);
    const mm = (v) => (1000 * v).toFixed(5);
    console.log(
      1 / pool.tickSeconds,
      radius,
      ...[d.isolated, d.playback, d.live, d.clock, d.means, d.contrasts, d.slope].map(mm),
    );
    if (radius === 0.1) {
      assert.ok(d.contrasts > 3 * d.means && d.slope < 0.001);
    }
    if (radius === 0.5) {
      assert.ok(d.means > 15 * d.contrasts && d.contrasts > 0);
      near(d.means - d.slope, pool.tickSeconds === DT ? 0.000552 : 0.000509, 1e-6);
    }
    if (radius === 1 && pool.tickSeconds === DT) {
      near(d.playback, -0.00660087, 1e-7);
      near(d.live, -0.00350090, 1e-7);
      near(before.raw, 0.768156, 1e-6);
      near(before.Q, 0.971881, 1e-6);
      near(edited.Q, 0.968714, 1e-6);
      const { slope } = a.tape;
      const substitute = play(slope.estimate, original.events);
      near(slope.bound, 0.00067698, 1e-8);
      near(substitute.Q, 0.971889, 1e-6);
      assert.ok(Math.abs(before.Q - substitute.Q) <= slope.bound);
      console.log(
        'Estimated contrast, payoff, common-program bound',
        slope.estimate.s,
        substitute.Q,
        slope.bound,
      );
      console.log(
        'Half-second suffix, raw, cost, fresh G, common Q pair, gap bound',
        before.raw,
        before.cost,
        before.G,
        before.Q,
        edited.Q,
        bound,
      );
    }
  }
}

// A mid-stroke fork owns both pending paths. Recording leaves the solver
// unchanged, even when a tick subdivides and one face spills.
const busy = new Pool(1.10);
busy.my.fill(2.0);
busy.sy.fill(0.2);
busy.hand.feed(0, 4, 2, true);
busy.hand.feed(0.3, 4, 3);
busy.hand.feed(0, 5, 2, true, 1);
busy.hand.feed(0.4, 5, 3, false, 1);
busy.step();
const copy = fork(busy);
assert.notEqual(copy.hand.paths[1].path[1], busy.hand.paths[1].path[1]);
const edge = station(0, 30, 'y').record(copy, 3);
for (let i = 0; i < 3; i++) {
  busy.step();
}
for (const key of ['h', 'mx', 'my', 'sx', 'sy', 'boundary', 'escaped', 'hand']) {
  assert.deepEqual(copy[key], busy[key]);
}
assert.ok(edge.events.filter((e) => e.t > 0).length > edge.ticks);
assert.ok(edge.events.some((e) => e.kind === 'spill' && e.ds !== 0));
replay(edge);
replay(station(80, 40, 'x').record(copy, 4));
assert.throws(() => play(A, [{ dm: 0, ds: 0, t: -1 }]), RangeError);
assert.throws(() => station(NX, 0), RangeError);
copy.h[k] = 0;
assert.throws(() => station().read(copy), RangeError);
