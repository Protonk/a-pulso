// Exercise the live pointer path, including the projection and sample clock.
import assert from 'node:assert/strict';
import { Contacts, sampleTime, waterHeight } from '../../site/freeboard/contact.js';
import { advance, DT, DX, NX, NY, Pool } from '../../site/freeboard/fluid.js';
import { camera, surface } from '../../site/freeboard/view.js';
import { REST } from '../../site/freeboard/dimensions.js';

function rig(w, h) {
  const pool = new Pool(), draw = surface();
  let mesh = draw(0, pool);
  const view = camera(w, h, () => mesh);
  const events = [];
  const controls = new Contacts(view, (...ev) => {
    pool.hand.feed(...ev);
    events.push([pool.tick, ...ev]);
  });
  function step() {
    pool.step();
  }
  function render() {
    mesh = draw(pool.time, pool);
  }
  return { pool, view, controls, step, render, events };
}

for (const [w, h] of [[393, 852], [1280, 820]]) {
  const { pool, view, controls, events, step, render } = rig(w, h);
  const point = (x, y, z) => view.project(x, y, z);
  controls.down(1, 0, ...point(5, -0.4));
  controls.move(1, 0.03, ...point(5, 2.5));
  assert.ok(events.length >= 2 && events[0][4] && Math.abs(events[0][3]) < 0.005);
  controls.move(1, 0.065, ...point(5, 6));
  const n = events.length;
  controls.move(1, 0.09, ...point(7, 6));
  assert.equal(events.length, n);
  controls.move(1, 0.14, ...point(7, 3));
  assert.ok(events[n][4] && Math.abs(events[n][2] - 7) < 0.02);
  controls.end(1);
  controls.down(2, 0.17, ...point(-1, 2));
  controls.move(2, 0.23, ...point(11, 2));
  assert.ok(events.at(-1)[2] > 9);
  controls.end(2);
  for (let i = 0; i < 50; i++) {
    step();
  }
  assert.ok(pool.hand.totalImpulse > 0 && pool.hand.totalImpulse <= 6.5 + 12 * pool.time);

  // A crest under the finger can be well above the old hit plane.
  const rising = rig(w, h);
  const p = rising.pool;
  p.hand.feed(0, 5, 4, true);
  p.hand.feed(0.32, 5, 1);
  for (let j = 0; j < 86; j++) {
    rising.step();
  }
  rising.render();
  const grab = point(5, 0.05, p.height(5, 0.05));
  assert.ok(view.point(...grab)[1] < 0);
  rising.controls.down(7, p.time, ...grab);
  assert.equal(rising.events.length, 1);
  assert.ok(Math.abs(rising.events[0][3] - 0.05) < 0.01);
  const before = p.hand.totalImpulse;
  for (let i = 0; i < 80; i++) {
    rising.step();
    rising.render();
    rising.controls.move(7, p.time, ...grab);
  }
  assert.equal(p.hand.totalImpulse, before);
  rising.controls.end(7);
  render();
  console.log(w, h, 'entry, exit, re-entry, crossing, crest and stationary contact passed');
}

// Deliver the recorded points as they arrive at a frame, without preloading
// the solver path. Render each frame so each new contact sees the moving water.
function catchWave(held, delay, rate, hz) {
  const { pool, view, controls, step, render, events } = rig(393, 852);
  const path = [];
  const count = Math.round(0.32 * rate);
  for (const t of [0, delay]) {
    for (let j = 0; j <= count; j++) {
      if (held && t && !j) {
        continue;
      }
      const u = j / count;
      path.push([t + 0.32 * u, j, ...view.project(5, t ? 1 + 3 * u : 4 - 3 * u)]);
    }
  }
  let elapsed = 0, last = 0, first = 0;
  for (let frame = 1; frame <= hz * 3.5; frame++) {
    const now = frame / hz;
    while (path.length && path[0][0] <= now + 1e-10) {
      const [stamp, j, x, y] = path.shift();
      const t = sampleTime(pool.time, elapsed, last * 1000, stamp * 1000);
      if (!j) {
        controls.down(10, t, x, y);
      } else {
        controls.move(10, t, x, y);
      }
      if (j === count && !held) {
        controls.end(10);
      }
    }
    elapsed = advance(elapsed, now - last, step);
    render();
    if (pool.hand.totalImpulse && !first) {
      first = now;
    }
    last = now;
  }
  assert.ok(first <= 1 / rate + 1 / hz + DT);
  const replay = new Pool();
  for (let j = 0; j < pool.tick; j++) {
    while (events.length && events[0][0] === j) {
      const [, t, x, y, begin, slot] = events.shift();
      replay.hand.feed(t, x, y, begin, slot);
    }
    replay.step();
  }
  assert.equal(pool.inspect().energy, replay.inspect().energy);
  return pool.escaped * 1000;
}
for (const [rate, hz] of [[60, 60], [120, 60], [120, 120], [30, 60], [60, 30]]) {
  const lift = catchWave(false, 1.35, rate, hz);
  const hold = catchWave(true, 1.35, rate, hz);
  assert.ok(hold > 7 && lift > 7 && Math.abs(hold / lift - 1) < 0.05);
  console.log(rate, 'samples/s', hz, 'Hz. Litres, lifted and held', lift.toFixed(3), hold.toFixed(3));
}
for (const delay of [0.75, 1.75]) {
  assert.equal(catchWave(true, delay, 60, 60), 0);
}

// A resting thumb cannot block the moving hand. Force from one pointer
// should never be interpolated across the gap to the other.
function twoPointers(thumb) {
  const { pool, view, controls, step } = rig(393, 852);
  if (thumb) {
    controls.down(3, 0, ...view.project(1, 2));
  }
  controls.down(4, 0, ...view.project(5, 3));
  for (let i = 1; i <= 12; i++) {
    controls.move(4, i / 60, ...view.project(5 + i * 0.1, 3));
    step();
    step();
  }
  if (thumb) {
    controls.end(3);
  }
  controls.move(4, 0.25, ...view.project(6.5, 3));
  for (let j = 0; j < 12; j++) {
    step();
  }
  return pool.inspect();
}
const solo = twoPointers(false);
assert.ok(solo.totalImpulse > 1);
assert.deepEqual(twoPointers(true), solo);

// Sample the crests just beyond both moving fingers and the troughs
// where they started.
const duet = rig(393, 852);
for (let slot = 0; slot < 2; slot++) {
  duet.controls.down(slot, 0, ...duet.view.project(3 + 4 * slot, 2.5));
}
for (let i = 1; i <= 9; i++) {
  duet.controls.move(0, i / 60, ...duet.view.project(3, 2.5 + i * 0.08));
  duet.controls.move(1, i / 60, ...duet.view.project(7, 2.5 - i * 0.06));
  duet.step();
  duet.step();
}
for (const [x, y] of [[3, 3.3], [7, 1.8]]) {
  const front = duet.pool.height(x, y), wake = duet.pool.height(x, 2.5);
  assert.ok(front > REST + 0.075 && wake < REST - 0.04 && front - wake > 0.13);
}
assert.ok(duet.pool.hand.totalImpulse < 6.5 && duet.pool.hand.totalSupplied < 3.3);
// The renderer must see both currents, including their direction.
const vertices = surface()(duet.pool.time, duet.pool);
assert.ok(vertices.every(Number.isFinite));
const across = vertices.filter((_, i) => i % 7 === 5);
assert.ok(Math.min(...across) < -0.1 && Math.max(...across) > 0.1);

// Speed up a one-metre drag through the change from fingertip to broad sweep.
let previous = 0;
for (const speed of [0.75, 1.5, 3, 4, 5, 5.5, 6, 8, 12]) {
  const p = new Pool();
  p.hand.feed(0, 4.5, 2.5, true);
  p.hand.feed(1 / speed, 5.5, 2.5);
  for (let j = 0; j <= Math.ceil(1 / (DT * speed)); j++) {
    p.step();
  }
  assert.ok(p.hand.totalImpulse > previous, `Impulse fell at ${speed} m/s`);
  previous = p.hand.totalImpulse;
}

// Waiting with no events must not dilute the first movement.
function flick(wait) {
  const { controls, pool, view, step } = rig(393, 852);
  controls.down(1, 0, ...view.project(5, 2.5));
  for (let j = 0; j < wait * 120; j++) {
    step();
  }
  for (let i = 1; i <= 4; i++) {
    controls.move(1, wait + i / 60, ...view.project(5 + 0.25 * i, 2.5));
    step();
    step();
  }
  return pool.hand.totalImpulse;
}
assert.ok(Math.abs(flick(1) - flick(0)) < 1e-8);
console.log('Two fingers, surface currents, speed response, parked thumb and hold-then-flick passed');

// A tap costs work on release. A hold (even across a stalled frame)
// and cancelled contact do nothing. Replay needs no wall clock.
for (const release of ['tap', 'hold', 'cancel']) {
  const { pool, controls, view, step, events } = rig(1100, 760);
  const point = view.project(5, 2.5);
  controls.down(8, 0, ...point, 0);
  for (let i = 0; i < 8; i++) {
    step();
  }
  assert.equal(pool.hand.totalImpulse, 0);
  if (release === 'cancel') {
    controls.end(8);
  } else {
    controls.up(8, 0.08, ...point, release === 'tap' ? 0.08 : 0.6);
  }
  for (let i = 0; i < 12; i++) {
    step();
  }
  if (release !== 'tap') {
    assert.equal(pool.hand.totalImpulse, 0);
    continue;
  }
  assert.equal(events.at(-1)[4], 'tap');
  assert.ok(pool.hand.totalImpulse > 0 && pool.hand.totalImpulse < 0.1);
  assert.ok(pool.hand.totalSupplied > 0 && pool.hand.totalSupplied < 0.02);
  assert.ok(Math.abs(pool.inspect().mass - 50 * REST) < 1e-9);
  const replay = new Pool();
  for (let i = 0; i < pool.tick; i++) {
    for (const [tick, ...event] of events) {
      if (tick === i) {
        replay.hand.feed(...event);
      }
    }
    replay.step();
  }
  assert.deepEqual(replay.h, pool.h);
  assert.equal(replay.hand.totalSupplied, pool.hand.totalSupplied);
}
console.log('Tap, replay, hold and cancellation passed');

// The rendered mesh and contact raycast use the solver surface without a
// decorative height offset, both at rest and after a uniform displacement.
const atRest = new Pool();
const drawSurface = surface();
const restMesh = drawSurface(3, atRest).slice();
assert.deepEqual(drawSurface(4, atRest), restMesh);
for (let i = 2; i < restMesh.length; i += 7) {
  assert.ok(Math.abs(restMesh[i] - REST) < 1e-6);
}
assert.ok(Math.abs(waterHeight(restMesh, 5, 2.5, 0, 0) - REST) < 1e-6);
atRest.h.fill(REST + 0.18);
const raisedMesh = drawSurface(4, atRest);
assert.ok(Math.abs(waterHeight(raisedMesh, 5, 2.5, 0, 0) - (REST + 0.18)) < 1e-6);

// Prescribe a cos z + b cos 3z. The actual surface value is a + b, even
// when it has the opposite sign from the average over the upper half.
const currents = new Pool();
const currentX = new Float64Array(NX * NY), currentY = new Float64Array(NX * NY);
function setProfile(k, m, s, face, a, b) {
  const h = currents.h[k];
  m[k] = h * 2 / Math.PI * (a - b / 3);
  s[k] = h * 2 * Math.SQRT2 / Math.PI * (a + b / 3) - m[k];
  face[k] = h * (a + b);
}
for (let j = 0; j < NY; j++) {
  for (let i = 0; i < NX; i++) {
    const k = j * NX + i, x = (i + 0.5) * DX, y = (j + 0.5) * DX;
    currents.h[k] += 0.02 * y;
    setProfile(k, currents.mx, currents.sx, currentX, 0.12 * x, 0.05 * x - 0.08 * y);
    setProfile(k, currents.my, currents.sy, currentY, 0.5, -1);
  }
}
assert.ok(currents.my[0] + currents.sy[0] > 0);
const currentMesh = surface()(0, currents);
const ux = currentMesh.filter((_, i) => i % 7 === 4);
assert.ok(Math.min(...ux) < -0.1 && Math.max(...ux) > 1.2);
for (let i = 0; i < currentMesh.length; i += 7 * 37) {
  const x = currentMesh[i], y = currentMesh[i + 1], h = currents.height(x, y);
  assert.ok(Math.abs(currentMesh[i + 4] - currents.sample(currentX, x, y) / h) < 1e-5);
  assert.ok(Math.abs(currentMesh[i + 5] - currents.sample(currentY, x, y) / h) < 1e-5);
}
console.log('Rest and raised surface contact plus reconstructed surface currents passed');
