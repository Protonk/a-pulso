import { scene } from './view.js';
import { World } from './runoff.js';
import { advance, DT, DX, G, NX, NY } from './fluid.js';
import { L, REST, W } from './dimensions.js';

const canvas = document.querySelector('canvas'), hint = document.querySelector('p');
const reset = document.querySelector('button');
const params = new URLSearchParams(location.search), debug = params.has('dev');
const options = debug && params.has('mesh') ? { pattern: params.get('mesh'), nx: 36, ny: 18 } : {};
let view, pool, active = null;
try {
  view = scene(canvas, options);
} catch (error) {
  hint.textContent = 'Freeboard needs WebGL 2.';
  reset.hidden = true;
  throw error;
}
let recording = [], replay = [], cursor = 0, paused = false;
let last = performance.now(), elapsed = 0, frameTime = 0, cap = 2;
const lag = .022;
function restart() {
  active = null;
  paused = false;
  pool = new World();
  elapsed = 0;
  last = performance.now();
  cursor = 0;
  recording = [];
  replay = [];
  hint.style.opacity = 1;
}
restart();
reset.onclick = restart;
function input(t, x, y, begin) {
  if (debug) recording.push([pool.tick, t, x, y, begin]);
  pool.hand.feed(t, x, y, begin);
  if (!begin) hint.style.opacity = 0;
}
function local(e) {
  const [x, y] = view.point(e.clientX, e.clientY, REST - pool.escaped / (L * W));
  return [x, y];
}
const inside = (x, y) => x >= 0 && x <= L && y >= 0 && y <= W;
function feed(e, begin = false) {
  const [x, y] = local(e);
  const stamp = e.timeStamp > 1e10 ? performance.now() : e.timeStamp;
  const t = pool.time + elapsed + lag + Math.min(.06, (stamp - last) * .001);
  input(Math.max(pool.time, t), Math.max(0, Math.min(L, x)), Math.max(0, Math.min(W, y)), begin);
}
canvas.addEventListener('pointerdown', (e) => {
  if (active !== null || e.button !== 0 || !inside(...local(e))) return;
  active = e.pointerId;
  if (e.isTrusted) canvas.setPointerCapture(active);
  canvas.style.cursor = 'grabbing';
  feed(e, true);
});
canvas.addEventListener('pointermove', (e) => {
  if (active === null) canvas.style.cursor = inside(...local(e)) ? 'grab' : '';
  if (active !== e.pointerId) return;
  const batch = e.getCoalescedEvents?.();
  if (batch?.length) { for (const sample of batch) feed(sample); }
  else feed(e);
});
for (const event of ['pointerup', 'pointercancel', 'lostpointercapture']) {
  canvas.addEventListener(event, (e) => {
    if (active !== e.pointerId) return;
    if (event === 'pointerup') feed(e);
    active = null;
    canvas.style.cursor = '';
  });
}
canvas.addEventListener('keydown', (e) => {
  const dir = { ArrowUp: [0, -1], ArrowDown: [0, 1], ArrowLeft: [-1, 0], ArrowRight: [1, 0] }[e.key];
  if (!dir || e.repeat || active !== null) return;
  e.preventDefault();
  const [a, b] = view.point(0, 0), [c, d] = view.point(...dir);
  const k = 1.85 / Math.hypot(c - a, d - b), dx = (c - a) * k, dy = (d - b) * k;
  input(pool.time, 5 - dx, 2.5 - dy, true);
  input(pool.time + .38, 5 + dx, 2.5 + dy, false);
});
function tick() {
  while (cursor < replay.length && replay[cursor][0] <= pool.tick) {
    const [, t, x, y, first] = replay[cursor++];
    pool.hand.feed(t, x, y, first);
  }
  pool.step();
}
function draw() {
  view.draw(pool.time, pool);
}
function resize() {
  view.resize(cap);
  draw();
}
globalThis.addEventListener('resize', resize);
document.addEventListener('visibilitychange', () => {
  last = performance.now();
  active = null;
});
canvas.addEventListener('webglcontextlost', (e) => {
  e.preventDefault();
  paused = true;
});
canvas.addEventListener('webglcontextrestored', () => {
  view = scene(canvas, options);
  paused = false;
});
function frame(now) {
  const dt = Math.max(0, (now - last) * .001);
  last = now;
  if (!paused && !document.hidden) {
    frameTime = frameTime * .94 + .06 * dt * 1000;
    if (frameTime > 28 && cap > 1 && pool.time > 1 && devicePixelRatio > 1) {
      cap = Math.max(1, cap - .5);
      view.resize(cap);
      frameTime = 16;
    }
    elapsed = advance(elapsed, dt, tick);
    draw();
  }
  requestAnimationFrame(frame);
}
if (debug) {
  globalThis.freeboard = {
    get pool() {
      return pool;
    },
    get view() {
      return view;
    },
    get record() {
      return recording.slice();
    },
    replay(events, seconds) {
      restart();
      hint.style.opacity = 0;
      replay = events;
      paused = seconds !== undefined;
      if (paused) this.advance(seconds);
    },
    advance(seconds) {
      for (let i = 0; i < Math.round(seconds / DT); i++) tick();
      draw();
    },
    pause(value = true) {
      paused = value;
    },
    inspect(x = 5, y = 2.5) {
      const k = Math.min(NY - 1, Math.max(0, Math.floor(y / DX))) * NX +
        Math.min(NX - 1, Math.max(0, Math.floor(x / DX)));
      const h = pool.h[k], u = pool.mx[k] / h, v = pool.my[k] / h;
      return {
        ...pool.inspect(),
        frameTime,
        h,
        u,
        v,
        localEnergy: .5 * (h * (u * u + v * v) + G * (h - REST) ** 2),
      };
    },
  };
}
requestAnimationFrame(frame);
