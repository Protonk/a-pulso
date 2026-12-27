import { surfaceVelocity } from '../motion.js';
import { Traces } from './traces.js';
import { scene } from './view.js';
import { World } from './runoff.js';
import { advance, DT, DX, G, NX, NY } from './fluid.js';
import { REST } from './dimensions.js';
import { Contacts, sampleTime } from './contact.js';

const canvas = document.querySelector('canvas'), hint = document.querySelector('#hint');
const reset = document.querySelector('#reset'), about = document.querySelector('#about');
const params = new URLSearchParams(location.search);
const experiment = params.has('experiment'), debug = params.has('dev') || experiment;
const options = debug && params.has('mesh') ? { pattern: params.get('mesh'), nx: 36, ny: 18 } : {};
let view, pool, keyboard, preview, traces;
try {
  view = scene(canvas, options);
} catch (error) {
  hint.textContent = 'Freeboard needs WebGL 2.';
  reset.hidden = true;
  throw error;
}
let recording = [], replay = [], cursor = 0, paused = false;
let last = performance.now(), elapsed = 0, frameTime = 0, cap = 2;
const contacts = new Contacts(view, input);
function clearPreview() {
  if (!preview) return;
  preview = null;
  canvas.inert = false;
  hint.hidden = false;
}
function restart() {
  clearPreview();
  contacts.clear();
  keyboard = null;
  canvas.style.cursor = '';
  paused = false;
  pool = new World();
  traces = new Traces();
  elapsed = 0;
  last = performance.now();
  cursor = 0;
  recording = [];
  replay = [];
  hint.style.opacity = 1;
}
restart();
reset.onclick = restart;
function input(t, x, y, begin, slot = 0) {
  if (debug) recording.push([pool.tick, t, x, y, begin, slot]);
  pool.hand.feed(t, x, y, begin, slot);
}
function sample(e) {
  const stamp = e.timeStamp > 1e10 ? performance.now() : e.timeStamp;
  return [e.pointerId, sampleTime(pool.time, elapsed, last, stamp), e.clientX, e.clientY];
}
canvas.addEventListener('pointerdown', (e) => {
  if (e.button !== 0 || about.getClientRects().length || !contacts.down(...sample(e), e.timeStamp / 1000)) return;
  keyboard = null;
  if (e.isTrusted) canvas.setPointerCapture(e.pointerId);
  canvas.style.cursor = 'grabbing';
});
canvas.addEventListener('pointermove', (e) => {
  if (!contacts.slots.some(Boolean)) {
    canvas.style.cursor = view.hit(e.clientX, e.clientY) !== null ? 'grab' : '';
    return;
  }
  const batch = e.getCoalescedEvents?.();
  if (batch?.length) { for (const part of batch) contacts.move(...sample(part)); }
  else contacts.move(...sample(e));
});
for (const event of ['pointerup', 'pointercancel', 'lostpointercapture']) {
  canvas.addEventListener(event, (e) => {
    if (event === 'pointerup') contacts.up(...sample(e), e.timeStamp / 1000);
    else contacts.end(e.pointerId);
    if (!contacts.slots.some(Boolean)) canvas.style.cursor = '';
  });
}
canvas.addEventListener('keydown', (e) => {
  const dir = { ArrowUp: [0, -1], ArrowDown: [0, 1], ArrowLeft: [-1, 0], ArrowRight: [1, 0] }[e.key];
  if (!dir || e.repeat || contacts.slots.some(Boolean)) return;
  e.preventDefault();
  const [a, b] = view.point(0, 0), [c, d] = view.point(...dir);
  const k = 1.85 / Math.hypot(c - a, d - b), dx = (c - a) * k, dy = (d - b) * k;
  input(pool.time, 5 - dx, 2.5 - dy, true);
  keyboard = { start: pool.time, dx, dy };
});
function tick() {
  if (keyboard) {
    const { start, dx, dy } = keyboard;
    const f = Math.min(1, (pool.time + DT - start) / .38);
    input(start + .38 * f, 5 + (2 * f - 1) * dx, 2.5 + (2 * f - 1) * dy, false);
    if (f === 1) keyboard = null;
  }
  while (cursor < replay.length && replay[cursor][0] <= pool.tick) {
    const [, t, x, y, first, slot] = replay[cursor++];
    pool.hand.feed(t, x, y, first, slot);
  }
  pool.step();
  traces.advance(pool);
  if (pool.hand.totalImpulse > 0 && hint.style.opacity !== '0') hint.style.opacity = 0;
}
function draw() {
  const water = preview ?? pool;
  view.draw(water.time, water, preview ? null : traces);
}
function resize() {
  contacts.clear();
  view.resize(cap);
  draw();
}
globalThis.addEventListener('resize', resize);
document.addEventListener('visibilitychange', () => {
  last = performance.now();
  contacts.clear();
  keyboard = null;
  canvas.style.cursor = '';
});
canvas.addEventListener('webglcontextlost', (e) => {
  e.preventDefault();
  paused = true;
});
canvas.addEventListener('webglcontextrestored', () => {
  view = scene(canvas, options);
  contacts.clear();
  contacts.view = view;
  paused = !!preview;
  if (preview) draw();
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
    get marks() {
      return preview ? [] : structuredClone(traces.marks);
    },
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
      clearPreview();
      for (let i = 0; i < Math.round(seconds / DT); i++) tick();
      draw();
    },
    pause(value = true) {
      if (!value) clearPreview();
      paused = value;
    },
    inspect(x = 5, y = 2.5) {
      const k = Math.min(NY - 1, Math.max(0, Math.floor(y / DX))) * NX +
        Math.min(NX - 1, Math.max(0, Math.floor(x / DX)));
      const h = pool.h[k], u = pool.mx[k] / h, v = pool.my[k] / h;
      const du = pool.sx[k] / h, dv = pool.sy[k] / h;
      return {
        ...pool.inspect(),
        frameTime,
        h,
        u,
        v,
        surface: [surfaceVelocity(u, du), surfaceVelocity(v, dv)],
        upper: [u + du, v + dv],
        lower: [u - du, v - dv],
        localEnergy: .5 * (h * (u * u + v * v + du * du + dv * dv) + G * (h - REST) ** 2),
      };
    },
  };
}
if (experiment) {
  const lab = await import('./experiment.js');
  globalThis.freeboard.experiment = {
    ...lab,
    fork: (source = pool) => lab.fork(source),
    // Preview the water inside the rim. The running world and its
    // downstream sheets and puddles remain untouched until resume.
    show(branch) {
      preview = Object.assign(new World(), lab.fork(branch));
      paused = true;
      contacts.clear();
      canvas.inert = true;
      hint.hidden = true;
      draw();
    },
  };
}
requestAnimationFrame(frame);
