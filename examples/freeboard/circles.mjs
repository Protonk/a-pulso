// node examples/freeboard/circles.mjs
// Four circles and a lift. Change the normal stress before or after the lift.
import assert from 'node:assert/strict';
import { Pool } from '../../site/freeboard/fluid.js';
import { L, REST, W } from '../../site/freeboard/dimensions.js';
import { Slabs } from '../../site/freeboard/stress.js';
import { surfaceVelocity } from '../../site/motion.js';

const radius = 1.5, lap = 1.5, lift = 4 * lap;
function stir(Model, hz) {
  const pool = new Model(undefined, 1 / hz);
  for (let i = 0; i <= 60 * lift; i++) {
    const angle = 2 * Math.PI * i / (60 * lap);
    pool.hand.feed(i / 60, 5 + radius * Math.cos(angle), 2.5 + radius * Math.sin(angle), i === 0);
  }
  while (pool.tick < lift * hz) {
    pool.step();
  }
  return pool;
}

// A fixed ring of stations measures the surface current along the gesture.
function along(pool) {
  let sum = 0;
  for (let i = 0; i < 64; i++) {
    const angle = 2 * Math.PI * i / 64, c = Math.cos(angle), s = Math.sin(angle);
    const sample = (field) => pool.sample(field, 5 + radius * c, 2.5 + radius * s);
    const h = sample(pool.h);
    const tangent = (x, y) => (c * sample(y) - s * sample(x)) / h;
    sum += surfaceVelocity(tangent(pool.mx, pool.my), tangent(pool.sx, pool.sy));
  }
  return sum / 64;
}

// Keep both components of each current, depth and sweep order. No further contacts.
function afterLift(source, Model) {
  const pool = new Model(source.crest, source.tickSeconds);
  pool.tick = source.tick;
  pool.escaped = source.escaped;
  for (const field of ['h', 'mx', 'my', 'sx', 'sy']) {
    pool[field].set(source[field]);
  }
  assert.equal(along(pool), along(source));
  return pool;
}

for (const hz of [120, 240, 480]) {
  const player = stir(Pool, hz), control = stir(Slabs, hz);
  const branches = [player, control, afterLift(player, Slabs), afterLift(control, Pool)];
  const spent = branches.map((p) => p.hand.totalImpulse);
  console.log(
    'Ticks/s, central depression at lift in m (player, control)',
    hz,
    REST - player.height(5, 2.5),
    REST - control.height(5, 2.5),
  );
  for (const seconds of [0.5, 1, 2]) {
    for (const pool of branches) {
      while (pool.tick < (lift + seconds) * hz) {
        pool.step();
      }
      const { mass, escaped, low } = pool.inspect();
      assert.ok(low > 0 && Math.abs(mass + escaped - L * W * REST) < 1e-9);
    }
    assert.deepEqual(branches.map((p) => p.hand.totalImpulse), spent);
    const [playerOnly, controlOnly, switchToControl, switchToPlayer] = branches.map(along);
    console.log(
      'From lift (s), surface m/s (player, control, player to control, control to player)',
      seconds,
      playerOnly,
      controlOnly,
      switchToControl,
      switchToPlayer,
    );
    // Compare two histories under one rule, then two rules on one history.
    assert.ok(playerOnly > controlOnly && controlOnly > 0);
    assert.ok(playerOnly > switchToPlayer && switchToControl > controlOnly);
    if (seconds < 2) {
      assert.ok(playerOnly < switchToControl && switchToPlayer < controlOnly);
    } else {
      assert.ok(playerOnly > switchToControl && switchToPlayer > controlOnly);
    }
  }
}
