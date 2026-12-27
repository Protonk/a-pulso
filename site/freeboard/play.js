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
const debug = ['dev', 'toys', 'experiment'].some(key => params.has(key));
const options = debug && params.has('mesh') ? { pattern: params.get('mesh'), nx: 36, ny: 18 } : {};
let view, toys;
try {
  view = scene(canvas, options);
} catch (error) {
  hint.textContent = 'Freeboard needs WebGL 2.';
  reset.hidden = true;
  throw error;
}

function create(pool = new World(), paused = false) {
  return { pool, paused, traces: new Traces(), keyboard: null, recording: [], replay: [],
    cursor: 0, elapsed: 0, frameTime: 0, hooks: null, preview: false, hint: true };
}
let home = create(), run = home;
let last = performance.now(), cap = 2, lost = false;
const contacts = new Contacts(view, input);
function swap(next) {
  for (const c of contacts.slots) {
    if (c && canvas.hasPointerCapture(c.id)) canvas.releasePointerCapture(c.id);
  }
  contacts.clear();
  canvas.style.cursor = '';
  run = next ?? home;
  canvas.inert = run.preview;
  hint.hidden = run !== home;
  hint.style.opacity = run.hint ? 1 : 0;
  last = performance.now();
  draw();
}
// Reset sets down the current toy. Only a second reset refills the pool.
reset.onclick = () => {
  if (toys?.close()) return;
  home = create();
  swap(null);
};
function input(t, x, y, begin, slot = 0) {
  if (debug) run.recording.push([run.pool.tick, t, x, y, begin, slot]);
  run.pool.hand.feed(t, x, y, begin, slot);
}
function sample(e) {
  const stamp = e.timeStamp > 1e10 ? performance.now() : e.timeStamp;
  return [e.pointerId, sampleTime(run.pool.time, run.elapsed, last, stamp), e.clientX, e.clientY];
}
canvas.addEventListener('pointerdown', (e) => {
  if (e.button !== 0 || about.getClientRects().length || !contacts.down(...sample(e), e.timeStamp / 1000)) return;
  run.keyboard = null;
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
  input(run.pool.time, 5 - dx, 2.5 - dy, true);
  run.keyboard = { start: run.pool.time, dx, dy };
});

function tick(r) {
  if (run !== r) return;
  const { keyboard, pool, hooks } = r;
  if (keyboard) {
    const { start, dx, dy } = keyboard;
    const f = Math.min(1, (pool.time + DT - start) / .38);
    input(start + .38 * f, 5 + (2 * f - 1) * dx, 2.5 + (2 * f - 1) * dy, false);
    if (f === 1) r.keyboard = null;
  }
  while (r.cursor < r.replay.length && r.replay[r.cursor][0] <= pool.tick) {
    const [, t, x, y, first, slot] = r.replay[r.cursor++];
    pool.hand.feed(t, x, y, first, slot);
  }
  hooks?.beforeStep?.(pool);
  if (run !== r) return;
  pool.step();
  if (run !== r) return;
  r.traces.advance(pool);
  hooks?.afterStep?.(pool);
  if (run === r && r.hint && pool.hand.totalImpulse > 0) {
    r.hint = false;
    hint.style.opacity = 0;
  }
}
function draw() {
  if (lost) return;
  const r = run, extra = r.hooks?.mesh?.(r.pool);
  if (extra != null && (!(extra instanceof Float32Array) || extra.length % 21)) {
    throw new TypeError('Use a Float32Array with 21 entries per triangle');
  }
  if (run === r) view.draw(r.pool.time, r.pool, r.traces, extra);
}
// An extension failure cannot kill the player's animation loop.
function safe(action) {
  const r = run;
  try {
    action(r);
  } catch (e) {
    if (!r.fail) throw e;
    r.fail(e);
  }
}
function resize() {
  contacts.clear();
  if (!lost) view.resize(cap);
  safe(draw);
}
globalThis.addEventListener('resize', resize);
document.addEventListener('visibilitychange', () => {
  last = performance.now();
  contacts.clear();
  run.keyboard = null;
  canvas.style.cursor = '';
});
canvas.addEventListener('webglcontextlost', e => {
  e.preventDefault();
  lost = true;
});
canvas.addEventListener('webglcontextrestored', () => {
  view = scene(canvas, options);
  lost = false;
  last = performance.now();
  contacts.view = view;
  resize();
});
function render(r, now) {
  const dt = Math.max(0, (now - last) * .001);
  last = now;
  if (!r.paused && !document.hidden && !lost) {
    r.frameTime = r.frameTime * .94 + .06 * dt * 1000;
    if (r === home && r.frameTime > 28 && cap > 1 && r.pool.time > 1 && devicePixelRatio > 1) {
      cap = Math.max(1, cap - .5);
      view.resize(cap);
      r.frameTime = 16;
    }
    r.elapsed = advance(r.elapsed, dt, () => tick(r));
    if (run === r) draw();
  }
}
function frame(now) {
  safe(r => render(r, now));
  requestAnimationFrame(frame);
}

function pause(value = true) {
  if (typeof value !== 'boolean') throw new TypeError('Pass true to pause or false to resume');
  if (run.preview && !value) toys.close();
  run.paused = value;
  last = performance.now();
}

function steps(seconds) {
  const n = Math.round(seconds / DT);
  if (!Number.isFinite(seconds) || seconds < 0 || !Number.isSafeInteger(n)) {
    throw new RangeError('Advance by a finite nonnegative number of seconds');
  }
  return n;
}

function advanceBy(seconds) {
  const n = steps(seconds);
  if (run.preview) toys.close();
  const r = run;
  try {
    for (let i = 0; i < n && run === r; i++) tick(r);
    if (run === r) draw();
  } catch (e) {
    r.fail?.(e);
    throw e;
  } finally {
    last = performance.now();
  }
}

function replay(events, seconds, privateRun = false) {
  if (seconds !== undefined) steps(seconds);
  if (!Array.isArray(events) || !events.every((e, i) => Array.isArray(e) &&
      Number.isSafeInteger(e[0]) && e[0] >= (i ? events[i - 1][0] : 0) &&
      Number.isFinite(e[1]) && e[1] >= 0 && Number.isFinite(e[2]) && Number.isFinite(e[3]) &&
      [true, false, 'tap', undefined].includes(e[4]) && [0, 1, undefined].includes(e[5]))) {
    throw new TypeError('Use recorded Freeboard events in arrival order');
  }
  const copy = structuredClone(events);
  if (privateRun || toys.current) {
    toys.open(() => ({}), { source: new World(), paused: seconds !== undefined });
  } else {
    home = create(new World(), seconds !== undefined);
    swap(null);
  }
  run.hint = false;
  hint.style.opacity = 0;
  run.replay = copy;
  if (run.paused) advanceBy(seconds);
  return toys.current;
}

if (debug) {
  const { workshop } = await import('./workshop.js');
  toys = workshop({ home: () => home, visible: () => run, create, swap, advance: advanceBy, pause,
    replay: (events, seconds) => replay(events, seconds, true) });
  globalThis.freeboard = {
    toys,
    // The printed console recipes in earlier editions still work.
    experiment: toys,
    get marks() { return structuredClone(run.traces.marks); },
    get pool() { return run.pool; },
    get view() { return view; },
    get record() { return structuredClone(run.recording); },
    get paused() { return run.paused; },
    replay: (events, seconds) => replay(events, seconds),
    advance: advanceBy,
    pause,
    inspect(x = 5, y = 2.5) {
      const { pool, frameTime } = run;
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
  window.addEventListener('keydown', e => {
    if (!toys.current || e.repeat || e.metaKey || e.altKey || e.ctrlKey || about.getClientRects().length) return;
    if (e.key === 'Escape') toys.close();
    else safe(r => {
      if (r.hooks.key?.(e.code)) e.preventDefault();
    });
  });
}
draw();
requestAnimationFrame(frame);
