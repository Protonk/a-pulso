// Run with node examples/freeboard/spill.mjs. The decoder only learns
// the packet label, two depths, the rounded mean, arrival tick and bin.
import assert from 'node:assert/strict';
import { decodeSpill, spill, spillSign, watchSpill } from '../../site/freeboard/toys.js';
import { DT, firstLane, NX, NY } from '../../site/freeboard/fluid.js';
import { LANES, lengthOf, World } from '../../site/freeboard/runoff.js';
import { CREST } from '../../site/freeboard/dimensions.js';

const { world, readings } = spill();
assert.equal(world.runoff.count, 0);
assert.equal(readings.length, 294);
const resolved = readings.filter((t) => t.low > 0 || t.high < 0);
assert.equal(resolved.length, 20);
const sample = readings.find(({ record: r }) => r.tick === 269 && r.side === 3 && r.lane === 88);
assert.equal(sample.asOfTick, 270);
assert.equal(sample.receivedTick, 416);
assert.equal(sample.record.bin, 86);
assert.ok(sample.low > 0.019 && sample.high < 0.103);
assert.throws(() => decodeSpill({ ...sample.record, lane: 89 }), /slot/);
assert.throws(() => decodeSpill({ ...sample.record, lane: 0 }), /emission/);
assert.throws(() => decodeSpill({ ...sample.record, bin: 1 }), /landing/);
console.log('Resolved signs, tagged packets', resolved.length, readings.length);
console.log('Lane 88', sample);

// Audit a replay against the solver state saved at *release*, long before
// the packets land. A second path sends water over other sides of the pool.
function audit(x, to, delay, meanQuantum = 0.001) {
  const p = new World(), truth = new Map(), arrivals = new Map(), seen = new Set();
  const tag = (tick, side, lane) => [tick, side, lane].join('/');
  const rows = [];
  const stop = watchSpill(p, (row) => {
    const { record, ...answer } = row;
    const key = tag(record.tick, record.side, record.lane);
    assert.ok(!seen.has(key));
    seen.add(key);
    assert.equal(answer.receivedTick, p.tick);
    assert.equal(answer.asOfTick, record.tick + 1);
    const { side, lane } = record;
    const index = [lane, (lane + 1) * NX - 1, (NY - 1) * NX + lane, lane * NX][side];
    arrivals.set(key, (side % 2 ? p.sy : p.sx)[index] / p.h[index]);
    assert.deepEqual(Object.keys(record).sort(), [
      'bin',
      'crest',
      'depth',
      'landed',
      'lane',
      'lost',
      'mean',
      'meanError',
      'packet',
      'side',
      'tick',
    ]);
    assert.deepEqual(decodeSpill(JSON.parse(JSON.stringify(record))), answer);
    const s = truth.get(key);
    const { sign } = spillSign(record);
    if (sign !== null) {
      assert.equal(sign, Math.sign(s));
    }
    assert.ok(answer.low <= s && s <= answer.high, [key, answer.low, s, answer.high].join(' '));
    rows.push(row);
  }, { meanQuantum });
  p.hand.feed(0, x, 4, true);
  p.hand.feed(0.32, to, 1);
  p.hand.feed(delay, to, 1, true);
  p.hand.feed(delay + 0.32, x, 4);
  for (let tick = 0; tick < 600; tick++) {
    p.step();
    if (p.dt !== DT) {
      continue;
    }
    for (let i = 0; i < p.runoff.count; i++) {
      const k = p.runoff.active[i];
      if (p.runoff.born[k] !== tick * DT) {
        continue;
      }
      const slot = k % LANES, side = p.runoff.side[slot], lane = slot - firstLane(side);
      if (lane === 0 || lane === lengthOf(side) - 1) {
        continue;
      }
      const x = side % 2 ? (side === 1 ? NX - 1 : 0) : lane;
      const y = side % 2 ? lane : (side === 0 ? 0 : NY - 1);
      const j = y * NX + x;
      truth.set(tag(tick, side, lane), (side % 2 ? p.sy : p.sx)[j] / p.h[j]);
    }
  }
  stop();
  assert.equal(p.runoff.count, 0);
  assert.equal(truth.size, rows.length);
  return { p, rows, truth, arrivals };
}
const replay = audit(3, 4, 0.95);
assert.deepEqual(replay.rows, readings);
for (const key of ['h', 'mx', 'my', 'sx', 'sy', 'escaped']) {
  assert.deepEqual(replay.p[key], world[key]);
}
const key = (r) => [r.record.tick, r.record.side, r.record.lane].join('/');
const changed = (r) => replay.truth.get(key(r)) * replay.arrivals.get(key(r)) < 0;
const count = resolved.filter(changed).length;
assert.equal(count, 20);
assert.equal(readings.filter((r) => replay.truth.get(key(r)) * r.record.mean < 0).length, 152);
console.log('Changed sign by arrival', count, 'of', resolved.length);
console.log('At tick 270 and at tick 416', replay.truth.get(key(sample)), replay.arrivals.get(key(sample)));
assert.ok(changed(sample));

// Repeat without acquiring either depth in the record. The clock alone
// bounds the coefficient used by the sign comparison.
const reduced = spill({ signOnly: true }).readings;
assert.equal(reduced.length, readings.length);
assert.equal(reduced.filter((r) => r.sign !== null).length, 16);
assert.equal(reduced.filter((r) => r.sign !== null && changed(r)).length, 16);
for (const [j, { record, sign }] of reduced.entries()) {
  const { depth: _depth, lost: _lost, ...tag } = readings[j].record;
  assert.deepEqual(record, tag);
  assert.deepEqual(Object.keys(record).sort(), [
    'bin',
    'crest',
    'landed',
    'lane',
    'mean',
    'meanError',
    'packet',
    'side',
    'tick',
  ]);
  assert.equal(sign, spillSign(JSON.parse(JSON.stringify(record))).sign);
  if (sign !== null) {
    assert.equal(sign, Math.sign(replay.truth.get([tag.tick, tag.side, tag.lane].join('/'))));
  }
}
assert.equal(spillSign({ ...sample.record, landed: sample.record.tick + 90 }).sign, null);
assert.throws(() => spillSign({ ...sample.record, crest: 1.3 }), /standard rim/);
assert.throws(() => watchSpill(new World(1.3), () => {}, { signOnly: true }), /standard rim/);
console.log('With neither depth retained, 16 signs recovered and 16 changed by arrival');

// The symmetric release hides this timing issue. A coarser mean meter
// also needs a larger allowance.
const straight = audit(5, 5, 1.35);
const certain = straight.rows.filter((r) => r.low > 0 || r.high < 0);
assert.equal(straight.rows.length, 916);
assert.equal(certain.length, 228);
assert.ok(certain.every((r) => straight.truth.get(key(r)) * straight.arrivals.get(key(r)) > 0));
assert.equal(straight.rows.filter((r) => spillSign(r.record).sign !== null).length, 188);
assert.ok(audit(5, 5, 1.35, 0.01).rows.every((t) => t.record.meanError >= 0.005));

// A high plateau forces multiple accepted substeps. Packets combined
// under a single tag must carry no single-emission certificate.
const split = new World();
split.h.fill(CREST + 1.2);
let invalid = 0;
const detach = watchSpill(split, () => invalid++);
split.step();
assert.ok(split.runoff.count > 0 && split.dt < DT);
split.h.fill(1.12);
for (const field of [split.mx, split.my, split.sx, split.sy]) {
  field.fill(0);
}
for (let tick = 0; tick < 300; tick++) {
  split.step();
}
detach();
assert.equal(split.runoff.count, 0);
assert.equal(invalid, 0);
console.log('Landing audit and exclusion of merged packets passed.');
