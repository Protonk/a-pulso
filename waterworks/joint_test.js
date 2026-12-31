import assert from 'node:assert/strict';
import { DT, DX, G, NX, NY, Pool } from '../site/freeboard/fluid.js';
import { contactClock } from './contact_clock.js';
import { JointPool } from './joint.js';
import { prepare } from './pool.js';

const size = NX * NY;
const fields = ['h', 'mx', 'my', 'sx', 'sy'];
const near = (x, y, tolerance = 1e-12) => assert.ok(Math.abs(x - y) < tolerance, `${x} vs ${y}`);

Deno.test('all four mirrors preserve exact rest through the joint clock', () => {
  for (const depth of [0.11, 1.14, 1.42]) {
    const p = new JointPool(Infinity);
    p.h.fill(depth);
    let elapsed = 0;
    p.step({
      joint(s) {
        elapsed += s.dt;
        assert.ok(s.h.every((h) => h === depth));
        assert.deepEqual(s.depth, s.h);
        for (const a of [s.excess, s.x.mass, s.x.contrast, s.y.mass, s.y.contrast]) {
          assert.ok(a.every((v) => v === 0));
        }
      },
    });
    near(elapsed, DT);
    near(p.speed, 2 * Math.sqrt(G * depth));
    for (const a of [p.mx, p.my, p.sx, p.sy]) {
      assert.ok(a.every((v) => v === 0));
    }
  }
});

Deno.test('reversing a single wall-adjacent counterflow switches the tangential donor', () => {
  const dt = DT / 4;
  for (const axis of ['x', 'y']) {
    for (const q of [-0.375, 0.375]) {
      const p = new JointPool(Infinity, dt);
      p.h.fill(1);
      const x = axis === 'x', k = x ? 48 * NX : 96;
      const s = x ? p.sx : p.sy, m = x ? p.my : p.mx, t = x ? p.sy : p.sx;
      s.fill(q);
      m.fill(-0.2);
      t.fill(0.45);
      for (let i = 0; i < (x ? NY : NX); i++) {
        m[x ? i * NX : i] = 0.3;
        t[x ? i * NX : i] = 0.2;
      }
      const sign = Math.sign(q), fraction = Math.abs(q) * dt / DX;
      // The outward layer leaves at its old tangent speed. The other
      // imports from the next cell, mixes, then supplies the refill.
      const donor = (0.3 - sign * 0.2 + fraction * (-0.2 - sign * 0.45)) / (1 + fraction);
      const receiver = (1 - fraction) * (0.3 + sign * 0.2) + fraction * donor;
      p.step({
        joint(step) {
          assert.equal(step.dt, dt);
          assert.equal(step[axis].mass[k], 0);
          assert.equal(step[axis].contrast[k], q);
          near(step.excess[k], -sign * fraction);
          near(m[k] - sign * t[k], donor);
          near(m[k] + sign * t[k], receiver);
          const speed = Math.sqrt(G) + Math.abs(q);
          near(s[k], q * (1 - dt / DX * speed) / (1 + fraction));
        },
      });
    }
  }
});

Deno.test('opposing convergences cancel, genuine convergence exchanges once', () => {
  const k = 48 * NX + 96, dt = DT / 4;
  for (const [a, b] of [[0.3, -0.3], [0.3, 0.3], [-0.3, -0.3]]) {
    const p = new JointPool(Infinity, dt);
    p.h.fill(1);
    for (let j = -1; j <= 1; j++) {
      for (let i = -1; i <= 1; i++) {
        p.sx[k + j * NX + i] = -a * i;
        p.sy[k + j * NX + i] = -b * j;
      }
    }
    p.step({
      joint(s) {
        assert.equal(s.dt, dt);
        assert.equal(s.depth[k], 1);
        near(s.excess[k], (a + b) * dt / DX);
        if (a === -b) {
          assert.equal(s.excess[k], 0);
        }
      },
    });
  }
});

// Independent layer balances using outward normals. Accumulate the
// four forces on a half-column before giving up its excess water.
function half(p, k, sign, dt) {
  let depth = p.h[k], x = p.mx[k] + sign * p.sx[k], y = p.my[k] + sign * p.sy[k];
  for (const offset of [-1, 1, -NX, NX]) {
    const alongX = Math.abs(offset) === 1, direction = Math.sign(offset);
    const side = (i) => {
      const h = p.h[i], m = alongX ? p.mx[i] : p.my[i], s = alongX ? p.sx[i] : p.sy[i];
      const t = alongX ? p.my[i] + sign * p.sy[i] : p.mx[i] + sign * p.sx[i];
      const stress = Pool.normalStress(h, m, s);
      const speed = Math.sqrt(G * h) + Math.max(Math.abs(m + s), Math.abs(m - s)) / h;
      return { h, speed, t: t / h, normal: m + sign * s, stress: stress.mean + sign * stress.contrast };
    };
    const a = side(k), b = side(k + offset);
    const speed = Math.max(a.speed, b.speed);
    const rate = (direction * (a.normal + b.normal) - speed * (b.h - a.h)) / 2;
    const pressure = G * (a.h ** 2 + b.h ** 2) / 4;
    const force = direction * (pressure + (a.stress + b.stress) / 2) - speed * (b.normal - a.normal) / 2;
    const tangent = rate * (rate > 0 ? a.t : b.t);
    depth -= dt / DX * rate;
    x -= dt / DX * (alongX ? force : tangent);
    y -= dt / DX * (alongX ? tangent : force);
  }
  return { depth, x, y };
}

Deno.test('unequal neighbours contribute all four stresses and both momentum components', () => {
  const k = 48 * NX + 96, dt = DT / 4;
  for (const sign of [1, -1]) {
    const p = new JointPool(Infinity, dt);
    for (const [i, offset] of [0, -1, 1, -NX, NX].entries()) {
      p.h[k + offset] = 0.83 + i * 0.11;
      p.mx[k + offset] = 0.17 - i * 0.06;
      p.my[k + offset] = -0.31 + i * 0.04;
      p.sx[k + offset] = sign * (0.1 - i * 0.25);
      p.sy[k + offset] = sign * (0.28 - i * 0.13);
    }
    const send = half(p, k, sign, dt), receive = half(p, k, -sign, dt);
    const depth = (send.depth + receive.depth) / 2;
    const transfer = (send.depth - depth) / send.depth;
    assert.ok(transfer > 0);
    p.step({
      joint(s) {
        assert.equal(s.dt, dt);
        near(s.depth[k], depth);
        near(s.excess[k], sign * (send.depth - depth));
        for (const [axis, m, c] of [['x', p.mx, p.sx], ['y', p.my, p.sy]]) {
          near(m[k] + sign * c[k], send[axis] * (1 - transfer));
          near(m[k] - sign * c[k], receive[axis] + transfer * send[axis]);
        }
      },
    });
  }
});

Deno.test('the joint donor budget holds on rough water, with or without recording', () => {
  const p = new JointPool(Infinity), bare = new JointPool(Infinity);
  for (let k = 0; k < size; k++) {
    p.h[k] = 0.95 + 0.55 * Math.sin(k * 3.89);
    p.mx[k] = p.h[k] * Math.sin(k * 2.7);
    p.my[k] = p.h[k] * Math.cos(k * 3.3);
    p.sx[k] = p.h[k] * Math.cos(k * 4.2);
    p.sy[k] = p.h[k] * Math.sin(k * 5.8);
  }
  const start = p.inspect();
  for (const key of fields) {
    bare[key].set(p[key]);
  }
  let worst = 0;
  const h = p.h.slice();
  function joint(s) {
    assert.deepEqual(s.h, h);
    assert.deepEqual(s.depth, p.h);
    h.set(p.h);
    for (let k = 0; k < size; k++) {
      if ((k + 1) % NX === 0) {
        assert.equal(s.x.mass[k], 0);
        assert.equal(s.x.contrast[k], 0);
      }
      if (k >= size - NX) {
        assert.equal(s.y.mass[k], 0);
        assert.equal(s.y.contrast[k], 0);
      }
      for (const sign of [1, -1]) {
        const a = k % NX ? s.x.mass[k - 1] + sign * s.x.contrast[k - 1] : 0;
        const b = s.x.mass[k] + sign * s.x.contrast[k];
        const c = k >= NX ? s.y.mass[k - NX] + sign * s.y.contrast[k - NX] : 0;
        const d = s.y.mass[k] + sign * s.y.contrast[k];
        const out = Math.max(-a, 0) + Math.max(b, 0) + Math.max(-c, 0) + Math.max(d, 0);
        worst = Math.max(worst, out * s.dt / (DX * s.h[k]));
      }
    }
  }
  for (let i = 0; i < 8; i++) {
    p.step({ joint });
    bare.step();
    assert.ok(p.cfl <= 0.76 + 1e-14);
  }
  for (const key of fields) {
    assert.deepEqual(p[key], bare[key]);
  }
  assert.ok(worst > 0 && worst <= 0.76 + 1e-14);
  const end = p.inspect();
  near(end.mass, start.mass, 1e-10);
  assert.ok(end.low > 0 && Number.isFinite(end.energy) && end.energy < start.energy);
});

Deno.test('one contact precedes both substeps and each corner spills before damping', () => {
  const p = new JointPool(1);
  p.hand.feed(0, 5, 2.5, true);
  p.hand.feed(DT, 5.05, 2.5);
  const start = p.inspect(), order = [], sends = [];
  p.out = (side, lane, volume) => {
    if ((side === 0 || side === 3) && lane === 0) {
      sends.push(volume);
    }
  };
  p.step({
    afterHand() {
      order.push('hand');
      assert.ok(p.hand.totalImpulse > 0);
    },
    joint() {
      order.push('joint');
    },
    afterTransport() {
      order.push('water');
      if (!sends.length) {
        assert.equal(p.h[0], 1.12);
      }
    },
    afterSpill() {
      order.push('spill');
      if (sends.length === 2) {
        const dh = sends[0] / (DX * DX);
        near(p.h[0], 1.12 - 2 * dh);
        near(p.mx[0], dh * Math.sqrt(2 * G * 0.12 / 3));
        near(p.my[0], p.mx[0]);
        near(p.sx[0], p.mx[0]);
        near(p.sy[0], p.my[0]);
      }
    },
    afterMix() {
      order.push('mix');
    },
  });
  assert.equal(sends.length, 4);
  assert.equal(sends[0], sends[1]);
  const cycle = ['joint', 'water', 'spill', 'mix'];
  assert.deepEqual(order, ['hand', ...cycle, ...cycle]);
  near(p.inspect().mass + p.escaped, start.mass, 1e-10);
});

Deno.test('unsupported split observers and nonfinite inputs fail before reporting a step', () => {
  const p = new JointPool();
  let seen = false;
  const joint = () => {
    seen = true;
  };
  assert.throws(() => p.step({ joint, sweeps: {} }), TypeError);
  p.sy[3] = NaN;
  assert.throws(() => p.step({ joint }), RangeError);
  assert.equal(p.tick, 0);
  assert.equal(seen, false);
});

Deno.test('the separated contact clock at 1× reproduces the moving preparation', () => {
  const { water } = prepare({ tick: 95 });
  const { pool, summary, hoop } = contactClock(Pool, { ticks: 95 });
  for (const [i, key] of fields.entries()) {
    assert.deepEqual(pool[key], water.fields.subarray(size * i, size * (i + 1)));
  }
  assert.equal(pool.escaped, water.escaped);
  assert.equal(hoop.read().mode, 'free');
  assert.ok(summary.first > 77 * DT && summary.first <= 78 * DT);
  for (const Model of [Pool, JointPool]) {
    const result = contactClock(Model, { ticks: 5, subdivisions: 4 });
    assert.equal(result.summary.steps, 20);
    assert.equal(result.summary.first, null);
    assert.equal(result.summary.seconds, 5 * DT);
  }
});
