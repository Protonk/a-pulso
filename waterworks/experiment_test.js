import assert from 'node:assert/strict';
import { isDeepStrictEqual } from 'node:util';
import { DT, DX, NX, NY, Pool } from '../site/freeboard/fluid.js';
import { recordFilm } from '../site/waterworks/record.js';
import { Replay } from '../site/waterworks/replay.js';
import { follow, moving } from './experiment.js';
import { FittedPool } from './joint.js';

const cells = NX * NY;
const disk = { x: 9.85, y: 4.85, radius: 0.06, layer: 'upper', mg: 1, tick: 84 };
const near = (x, y, tolerance = 1e-12) => assert.ok(Math.abs(x - y) < tolerance, `${x} vs ${y}`);

function sameBits(a, b, name) {
  const bytes = (field) => new Uint8Array(field.buffer, field.byteOffset, field.byteLength);
  assert.ok(isDeepStrictEqual(bytes(a), bytes(b)), name);
}

function sameWater(a, b) {
  for (const key of ['h', 'mx', 'my', 'sx', 'sy', 'boundary']) {
    sameBits(a[key], b[key], key);
  }
  assert.equal(a.tick, b.tick);
  assert.equal(a.escaped, b.escaped);
}

// Use the Impulse recorder to prepare a new responding film after
// the omission. Its replay has neither live hand nor live hoop.
function checkFilm(run, skip) {
  const film = recordFilm({ skip });
  const replay = new Replay({ frames: film.frames, limit: 180, partial: [] }, [disk]).seek(180);
  sameWater(run.pool, replay.pool);
  sameBits(run.dye, replay.dye, 'corner drop');
  assert.equal(run.escaped, replay.balance.escaped);
  assert.equal(run.pool.escaped, film.escaped[180]);
  const rotor = film.frames[179][0];
  assert.equal(rotor.contact, 'hoop');
  for (const key of ['mode', 'omega', 'load']) {
    assert.equal(run.hoop[key], rotor[key]);
  }
  let hand = 0, hoop = 0;
  for (const frame of film.frames) {
    for (const push of frame) {
      if (push.contact === 'hoop') {
        hoop += push.work;
      } else {
        hand += push.work;
      }
    }
  }
  near(run.pool.hand.work, hand, 1e-9);
  near(run.hoop.waterWork, hoop, 1e-9);
}

for (const Water of [Pool, FittedPool]) {
  Deno.test(Water.name + ' gives identical water, hand and rotor with a clear or marked corner', () => {
    const clear = moving({ Water, disk: null });
    for (const method of ['donor', 'linear']) {
      const run = moving({ Water, method, disk });
      sameWater(run.pool, clear.pool);
      assert.deepEqual(run.pool.hand, clear.pool.hand);
      assert.deepEqual(run.hoop, clear.hoop);
      assert.equal(run.pool.out, null);
      assert.deepEqual(run.checks.map((row) => row.tick), [84, 114, 180]);
      for (const { totals: t } of run.checks) {
        near(t.lower, t.down - t.up - t.refill);
        near(t.upper + t.lower + t.escaped, 1);
      }
      for (const key of ['down', 'up', 'refill', 'escaped']) {
        assert.equal(run[key], run.checks.at(-1).totals[key]);
        assert.ok(run[key] > 0, key);
      }
      if (Water === Pool && method === 'donor') {
        checkFilm(run, 0);
      }
    }
  });
}

Deno.test('omitting the tick 84 hand chord follows the responding Impulse film', () => {
  assert.throws(() => moving({ skip: 2 }), RangeError);
  const run = moving({ disk, skip: true });
  checkFilm(run, 1);
  near(run.pool.escaped * 1000, 3.105398612, 1e-9);
});

Deno.test('constant concentration resolves two equal gross transfers and one corner refill', () => {
  const dt = DT / 8, shear = 0.25;
  for (const Water of [Pool, FittedPool]) {
    for (const method of ['donor', 'linear']) {
      const pool = new Water(undefined, dt), dye = new Float64Array(2 * cells);
      pool.h.fill(1);
      pool.h[NX - 1] = 3;
      pool.sy.fill(shear);
      // One mg per metre of column depth in each half. The uniform
      // y counterflow ends at two walls, each spanning NX columns.
      dye.set(pool.h);
      dye.set(pool.h, cells);
      const { observer, balance } = follow(pool, dye, method);
      pool.step(observer);
      near(balance.up, NX * shear * dt / DX);
      near(balance.down, NX * shear * dt / DX);
      assert.ok(pool.boundary[NX - 1] > 0 && pool.boundary[NX] > 0);
      near(balance.escaped, 2 * pool.escaped / (DX * DX));
      near(balance.refill, pool.escaped / (DX * DX));
      assert.ok(dye.every((m, i) => Math.abs(m - pool.h[i % cells]) < 1e-12));
    }
  }
});

Deno.test('a clipped lower drop at the endpoint counts only the delivered half', () => {
  const drop = { ...disk, tick: 0, layer: 'lower', x: 0, y: 1.5, mg: 2 };
  const run = moving({ end: 0, disk: drop });
  assert.equal(run.checks.length, 1);
  const { lower, upper } = run.checks[0].totals;
  near(lower, 1);
  assert.equal(upper, 0);
  assert.throws(() => moving({ end: 83, disk }), RangeError);
});
