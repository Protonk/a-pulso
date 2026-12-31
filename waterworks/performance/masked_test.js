import assert from 'node:assert/strict';
import { DX, NX, NY } from '../../site/freeboard/fluid.js';
import { firstSpill } from './history.js';
import { prepareSeries } from './series.js';

const cells = NX * NY, size = 2 * cells;

function spill(...addresses) {
  const lost = DX * DX / 2;
  return { exits: addresses.map((cell) => ({ cell, depth: 1, lost, selected: lost })) };
}

function sweep(stride = 1) {
  return { stride, face: new Float64Array(size), exchange: new Float64Array(cells) };
}

function check(history) {
  const trial = prepareSeries(history);
  let stats;
  const fields = trial.masked((report) => {
    stats = report;
  });
  assert.deepStrictEqual(stats.masks, trial.support());
  const dense = trial.dense();
  assert.equal(fields.length, history.length);
  for (const [j, field] of fields.entries()) {
    assert.equal(field.length, size);
    assert.deepStrictEqual(new BigUint64Array(field.buffer), new BigUint64Array(dense[j].buffer));
  }
  return { ...stats, fields };
}

Deno.test('masked coefficients at the first spill visit only reachable orders', () => {
  const { vertical, horizontal } = check(firstSpill());
  assert.equal(vertical, 3885);
  assert.equal(horizontal, 4521);
});

Deno.test('a subnormal term and one that underflows still visit the same orders', () => {
  function alternating(amount) {
    const steps = Array.from({ length: 16 }, (_, i) => {
      const s = sweep();
      s.exchange[0] = i % 2 ? -amount : amount;
      return s;
    });
    return check([...steps, spill(0)]);
  }
  const small = alternating(2 ** -67), tiny = alternating(2 ** -68);
  assert.equal(small.fields[16][0], 2 ** -1072);
  assert.equal(tiny.fields[16][0], 0);
  assert.equal(tiny.masks[0], 0x15555);
  assert.equal(tiny.masks[cells], 0xAAAA);
  assert.equal(tiny.vertical, small.vertical);
  assert.equal(tiny.horizontal, small.horizontal);
});

Deno.test('a spent address loses its old bits and its neighbour can still retain a sliver', () => {
  const s = sweep();
  s.face[0] = -0.75;
  s.face[1] = 0.25;
  s.face[2] = -(0.25 - 2 ** -55);
  s.face[3] = 0.75;
  const { masks, fields } = check([sweep(NX), s, spill(1, 3)]);
  assert.equal(masks[1], 0);
  assert.equal(fields[0][1], 0);
  assert.equal(masks[3], 1);
  assert.equal(fields[0][3], 2 ** -55);
  const none = spill(1);
  none.exits[0].selected = 0;
  const empty = check([s, none]);
  assert.equal(empty.vertical + empty.horizontal, 0);
  check([spill(0, cells - 1)]);
});

Deno.test('alternating directions, empty edges and full departures on every wall', () => {
  const rim = [];
  for (let i = 0; i < cells; i++) {
    if (i < NX || i >= cells - NX || i % NX === 0 || i % NX === NX - 1) {
      rim.push(i);
    }
  }
  const steps = Array.from({ length: 16 }, (_, j) => {
    const s = sweep(j % 2 ? 1 : NX);
    const rates = [0, -0.5, 0.5, -0, 0.25, -0.125, 0.5];
    for (let i = 0; i < size; i++) {
      const wall = s.stride === 1 ? (i + 1) % NX === 0 : i % cells >= cells - NX;
      if (!wall) {
        s.face[i] = rates[(i + j) % rates.length];
      }
      if (i < cells) {
        s.exchange[i] = rates[(i + 3 * j) % rates.length];
      }
    }
    return s;
  });
  check([...steps, spill(...rim)]);
});
