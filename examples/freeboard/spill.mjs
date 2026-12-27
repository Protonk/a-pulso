// Run with node examples/freeboard/spill.mjs. The decoder only learns
// the packet label, two depths, the rounded mean, arrival tick and bin.
import assert from 'node:assert/strict';
import { spill, spillSign, decodeSpill, watchSpill } from '../../site/freeboard/experiment.js';
import { DT, NX, NY, firstLane } from '../../site/freeboard/fluid.js';
import { World, LANES, lengthOf } from '../../site/freeboard/runoff.js';
import { CREST } from '../../site/freeboard/dimensions.js';

const { world, readings } = spill();
assert.equal(world.runoff.count, 0);
assert.equal(readings.length, 902);
const resolved = readings.filter(t => t.low > 0 || t.high < 0);
assert.equal(resolved.length, 234);
const sample = readings.find(({ record: r }) => r.tick === 260 && r.side === 2 && r.lane === 74);
assert.equal(sample.record.landed, 448);
assert.equal(sample.record.bin, 75);
assert.ok(sample.low > .028 && sample.high < .095);
assert.throws(() => decodeSpill({ ...sample.record, lane: 0 }), /emission/);
assert.throws(() => decodeSpill({ ...sample.record, bin: 1 }), /landing/);
console.log('Resolved signs, tagged packets', resolved.length, readings.length);
console.log('Lane 74', sample);

// Audit a replay against the solver state saved at *release*, long before
// the packets land. A second path sends water over other sides of the pool.
function audit(x, to, delay) {
  const p = new World(), truth = new Map(), seen = new Set();
  const tag = (tick, side, lane) => [tick, side, lane].join('/');
  const rows = [];
  const stop = watchSpill(p, row => {
    const { record, ...answer } = row;
    const key = tag(record.tick, record.side, record.lane);
    assert.ok(!seen.has(key));
    seen.add(key);
    assert.equal(record.landed, p.tick);
    assert.deepEqual(Object.keys(record).sort(),
      ['bin', 'depth', 'landed', 'lane', 'lost', 'mean', 'side', 'tick']);
    assert.deepEqual(decodeSpill(JSON.parse(JSON.stringify(record))), answer);
    const s = truth.get(key);
    const sign = spillSign(record);
    if (sign !== null) assert.equal(sign, Math.sign(s));
    assert.ok(answer.low <= s && s <= answer.high, [key, answer.low, s, answer.high].join(' '));
    rows.push(row);
  });
  p.hand.feed(0, x, 4, true);
  p.hand.feed(.32, to, 1);
  p.hand.feed(delay, to, 1, true);
  p.hand.feed(delay + .32, x, 4);
  for (let tick = 0; tick < 600; tick++) {
    p.step();
    if (p.dt !== DT) continue;
    for (let i = 0; i < p.runoff.count; i++) {
      const k = p.runoff.active[i];
      if (p.runoff.born[k] !== tick * DT) continue;
      const slot = k % LANES, side = p.runoff.side[slot], lane = slot - firstLane(side);
      if (lane === 0 || lane === lengthOf(side) - 1) continue;
      const x = side % 2 ? (side === 1 ? NX - 1 : 0) : lane;
      const y = side % 2 ? lane : (side === 0 ? 0 : NY - 1);
      const j = y * NX + x;
      truth.set(tag(tick, side, lane), (side % 2 ? p.sy : p.sx)[j] / p.h[j]);
    }
  }
  stop();
  assert.equal(p.runoff.count, 0);
  assert.equal(truth.size, rows.length);
  return { p, rows, truth };
}
const replay = audit(5, 5, 1.35);
assert.deepEqual(replay.rows, readings);
for (const key of ['h', 'mx', 'my', 'sx', 'sy', 'escaped']) assert.deepEqual(replay.p[key], world[key]);
console.log('Contrast at the end of emission tick 260', replay.truth.get('260/2/74'));
assert.ok(audit(3, 4, .95).rows.some(t => t.record.side % 2 === 1));

// Repeat without acquiring either depth in the record. The clock alone
// bounds the coefficient used by the sign comparison.
const reduced = spill({ signOnly: true }).readings;
assert.equal(reduced.length, readings.length);
assert.equal(reduced.filter(r => r.sign !== null).length, 204);
assert.equal(reduced.filter(r => r.sign === 1).length, 102);
for (const [j, { record, sign }] of reduced.entries()) {
  const { depth, lost, ...tag } = readings[j].record;
  assert.deepEqual(record, tag);
  assert.deepEqual(Object.keys(record).sort(), ['bin', 'landed', 'lane', 'mean', 'side', 'tick']);
  assert.equal(sign, spillSign(JSON.parse(JSON.stringify(record))));
  if (sign !== null) assert.equal(sign, Math.sign(replay.truth.get([tag.tick, tag.side, tag.lane].join('/'))));
}
assert.equal(spillSign({ ...sample.record, landed: sample.record.tick + 90 }), null);
assert.throws(() => watchSpill(new World(1.3), () => {}, { signOnly: true }), /standard rim/);
console.log('With neither depth retained, 204 signs recovered');

// A high plateau forces multiple accepted substeps. Packets combined
// under a single tag must carry no single-emission certificate.
const split = new World();
split.h.fill(CREST + 1.2);
let invalid = 0;
const detach = watchSpill(split, () => invalid++);
split.step();
assert.ok(split.runoff.count > 0 && split.dt < DT);
split.h.fill(1.12);
for (const field of [split.mx, split.my, split.sx, split.sy]) field.fill(0);
for (let tick = 0; tick < 300; tick++) split.step();
detach();
assert.equal(split.runoff.count, 0);
assert.equal(invalid, 0);
console.log('Landing audit and exclusion of merged packets passed.');
