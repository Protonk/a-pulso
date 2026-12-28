// What does matching a single spill predict? Run with Node from the repo root.
import assert from 'node:assert/strict';
import { DT, Hand, Pool } from '../../site/freeboard/fluid.js';
import { Slabs } from '../../site/freeboard/stress.js';
import { CREST, REST } from '../../site/freeboard/dimensions.js';
import { clock, slow } from '../../site/motion.js';

// The same hand path pushes both halves equally. With zero contrast the
// sweeps reduce to a single current. Recombine after each overflow, which
// would otherwise leave a contrast even with a uniform push.
class Average extends Slabs {
  constructor(rate) {
    super();
    this.rate = rate * REST ** 2;
    this.hand = new Hand(0);
  }
  mix(dt) {
    const { h, mx, my, sx, sy } = this;
    for (let i = 0; i < h.length; i++) {
      const decay = slow(clock(this.rate, dt, h[i]));
      mx[i] *= decay;
      my[i] *= decay;
    }
    sx.fill(0);
    sy.fill(0);
  }
}

function litres(pool, x = 5, delay = 1.35) {
  pool.hand.feed(0, x, 4, true);
  pool.hand.feed(0.32, x, 1);
  pool.hand.feed(delay, x, 1, true);
  pool.hand.feed(delay + 0.32, x, 4);
  while (pool.tick < Math.round((delay + 0.325) / pool.tickSeconds)) {
    pool.step();
  }
  if (x === 5) {
    assert.equal(pool.escaped, 0);
  }
  const spent = pool.hand.totalImpulse;
  while (pool.time < 3.5) {
    pool.step();
  }
  assert.equal(pool.hand.totalImpulse, spent);
  if (pool instanceof Average) {
    assert.equal(pool.inspect().shearEnergy, 0);
  }
  return pool.escaped * 1000;
}

// Bisection on one central pair only. Keep the rate fixed for all other tests.
const target = litres(new Pool());
let lo = 0.09, hi = 1;
for (let i = 0; i < 20; i++) {
  const rate = (lo + hi) / 2;
  if (litres(new Average(rate)) > target) {
    lo = rate;
  } else {
    hi = rate;
  }
}
const rate = Number(((lo + hi) / 2).toFixed(5));
console.log('Fitted rate at rest', rate, 'per second');
console.log('x (m)   Delay (s)   Two layers (L)   Average (L)');
for (const x of [5, 2.5]) {
  for (const d of [1.15, 1.25, 1.35, 1.45, 1.55]) {
    const full = litres(new Pool(), x, d), mean = litres(new Average(rate), x, d);
    console.log(x.toFixed(1), '   ', d, '      ', full.toFixed(3), '         ', mean.toFixed(3));
    if (d === 1.35 && x === 5) {
      assert.ok(Math.abs(mean - full) < 0.001);
    }
    if (d === 1.35 && x === 2.5) {
      assert.ok(mean - full > 1);
    }
  }
}

console.log('Same grid and gestures, changing the two-layer solver tick');
for (const tick of [DT, DT / 2, DT / 4]) {
  console.log(1 / tick, 'Hz', litres(new Pool(CREST, tick)).toFixed(3), 'L');
}
