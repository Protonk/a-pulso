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
const debug = ['dev', 'toys', 'experiment'].some((key) => params.has(key));
const options = debug && params.has('mesh') ? { pattern: params.get('mesh'), nx: 36, ny: 18 } : {};
// A second link can isolate display antialiasing on an affected phone.
// It leaves the simulation, picking mesh and toy controls alone.
if (params.get('aa') === '0') {
  options.antialias = false;
}
let view, toys;
try {
  view = scene(canvas, options);
} catch (error) {
  hint.textContent = 'Freeboard needs WebGL 2.';
  reset.hidden = true;
  throw error;
}

function create(pool = new World(), paused = false) {
  return {
    pool,
    paused,
    traces: new Traces(),
    keyboardStroke: null,
    recording: [],
    replay: [],
    replayIndex: 0,
    elapsed: 0,
    frameTimeMs: 0,
    hooks: null,
    preview: false,
    needsDraw: false,
    hint: true,
    pending: null,
  };
}
let home = create();
let run = home;
let lastFrameMs = performance.now();
let pixelRatioLimit = 2;
let contextLost = false;
const contacts = new Contacts(view, input);
function swap(next, initialMesh) {
  const refocus = run.preview && run.hadCanvasFocus;
  finishAdvance(run, false);
  for (const c of contacts.slots) {
    if (c && canvas.hasPointerCapture(c.id)) {
      canvas.releasePointerCapture(c.id);
    }
  }
  contacts.clear();
  canvas.style.cursor = '';
  run = next ?? home;
  if (run.preview) {
    run.hadCanvasFocus = document.activeElement === canvas;
  }
  canvas.inert = run.preview;
  if (refocus && document.activeElement === document.body) {
    canvas.focus({ preventScroll: true });
  }
  hint.hidden = run !== home;
  hint.style.opacity = run.hint ? 1 : 0;
  lastFrameMs = performance.now();
  if (!contextLost) {
    view.draw(run.pool.time, run.pool, run.traces, initialMesh);
  }
}
// Reset sets down the current toy. Only a second reset refills the pool.
reset.onclick = () => {
  if (toys?.close()) {
    return;
  }
  home = create();
  swap(null);
};
function input(t, x, y, action, slot = 0) {
  if (debug) {
    run.recording.push([run.pool.tick, t, x, y, action, slot]);
  }
  run.pool.hand.feed(t, x, y, action, slot);
}
function pointerSample(e) {
  const eventTimeMs = e.timeStamp > 1e10 ? performance.now() : e.timeStamp;
  return [
    e.pointerId,
    sampleTime(run.pool.time, run.elapsed, lastFrameMs, eventTimeMs),
    e.clientX,
    e.clientY,
  ];
}
canvas.addEventListener('pointerdown', (e) => {
  if (e.button !== 0 || about.getClientRects().length) {
    return;
  }
  if (!contacts.down(...pointerSample(e), e.timeStamp / 1000)) {
    return;
  }
  run.keyboardStroke = null;
  if (e.isTrusted) {
    canvas.setPointerCapture(e.pointerId);
  }
  canvas.style.cursor = 'grabbing';
});
canvas.addEventListener('pointermove', (e) => {
  if (!contacts.slots.some(Boolean)) {
    canvas.style.cursor = view.hit(e.clientX, e.clientY) !== null ? 'grab' : '';
    return;
  }
  const batch = e.getCoalescedEvents?.();
  if (batch?.length) {
    for (const part of batch) {
      contacts.move(...pointerSample(part));
    }
  } else {
    contacts.move(...pointerSample(e));
  }
});
for (const event of ['pointerup', 'pointercancel', 'lostpointercapture']) {
  canvas.addEventListener(event, (e) => {
    if (event === 'pointerup') {
      contacts.up(...pointerSample(e), e.timeStamp / 1000);
    } else {
      contacts.end(e.pointerId);
    }
    if (!contacts.slots.some(Boolean)) {
      canvas.style.cursor = '';
    }
  });
}
canvas.addEventListener('keydown', (e) => {
  const dir = { ArrowUp: [0, -1], ArrowDown: [0, 1], ArrowLeft: [-1, 0], ArrowRight: [1, 0] }[e.key];
  if (!dir || e.defaultPrevented || e.repeat || contacts.slots.some(Boolean)) {
    return;
  }
  e.preventDefault();
  const [originX, originY] = view.point(0, 0);
  const [x, y] = view.point(...dir);
  const scale = 1.85 / Math.hypot(x - originX, y - originY);
  const dx = (x - originX) * scale;
  const dy = (y - originY) * scale;
  input(run.pool.time, 5 - dx, 2.5 - dy, true);
  run.keyboardStroke = { start: run.pool.time, dx, dy };
});

function tick(session) {
  if (run !== session) {
    return;
  }
  const { keyboardStroke, pool, hooks } = session;
  if (keyboardStroke) {
    const { start, dx, dy } = keyboardStroke;
    const f = Math.min(1, (pool.time + DT - start) / 0.38);
    input(start + 0.38 * f, 5 + (2 * f - 1) * dx, 2.5 + (2 * f - 1) * dy, false);
    if (f === 1) {
      session.keyboardStroke = null;
    }
  }
  while (session.replayIndex < session.replay.length && session.replay[session.replayIndex][0] <= pool.tick) {
    const [, t, x, y, action, slot] = session.replay[session.replayIndex++];
    pool.hand.feed(t, x, y, action, slot);
  }
  hooks?.beforeStep?.(pool);
  if (run !== session) {
    return;
  }
  pool.step(session.traces);
  if (run !== session) {
    return;
  }
  session.traces.illuminate(pool);
  hooks?.afterStep?.(pool);
  if (run === session && session.hint && pool.hand.totalImpulse > 0) {
    session.hint = false;
    hint.style.opacity = 0;
  }
}
function geometry(session) {
  const extra = session.hooks?.mesh?.(session.pool);
  if (extra !== null && extra !== undefined && (!(extra instanceof Float32Array) || extra.length % 21)) {
    throw new TypeError('Use a Float32Array with 21 entries per triangle');
  }
  return extra;
}
function draw() {
  if (contextLost) {
    return;
  }
  const session = run;
  session.needsDraw = false;
  const extra = geometry(session);
  if (run === session) {
    view.draw(session.pool.time, session.pool, session.traces, extra);
  }
}
// An extension failure cannot kill the player's animation loop.
function withRunGuard(action) {
  const session = run;
  try {
    action(session);
  } catch (e) {
    if (!session.fail) {
      throw e;
    }
    session.fail(e);
  }
}
function resize() {
  contacts.clear();
  if (!contextLost) {
    view.resize(pixelRatioLimit);
  }
  withRunGuard(draw);
}
globalThis.addEventListener('resize', resize);
document.addEventListener('visibilitychange', () => {
  lastFrameMs = performance.now();
  contacts.clear();
  run.keyboardStroke = null;
  canvas.style.cursor = '';
});
canvas.addEventListener('webglcontextlost', (e) => {
  e.preventDefault();
  contextLost = true;
});
canvas.addEventListener('webglcontextrestored', () => {
  view = scene(canvas, options);
  contextLost = false;
  lastFrameMs = performance.now();
  contacts.view = view;
  resize();
});
function advanceBatch(session) {
  // Use the player's frame loop for long runs. Give control back
  // between batches, even if a hook replaces the running toy.
  const pending = session.pending;
  const deadline = performance.now() + 12;
  do {
    pending.remaining--;
    tick(session);
  } while (session.pending === pending && pending.remaining && performance.now() < deadline);
  if (session.pending === pending) {
    draw();
    if (!pending.remaining && session.pending === pending) {
      finishAdvance(session, true);
    }
  }
}

function render(session, now) {
  const dt = Math.max(0, (now - lastFrameMs) * 0.001);
  lastFrameMs = now;
  if (document.hidden || contextLost) {
    return;
  }
  if (session.pending) {
    advanceBatch(session);
  } else if (!session.paused) {
    session.frameTimeMs = session.frameTimeMs * 0.94 + 0.06 * dt * 1000;
    if (
      session === home && session.frameTimeMs > 28 && pixelRatioLimit > 1 && session.pool.time > 1 &&
      devicePixelRatio > 1
    ) {
      pixelRatioLimit = Math.max(1, pixelRatioLimit - 0.5);
      view.resize(pixelRatioLimit);
      session.frameTimeMs = 16;
    }
    session.elapsed = advance(session.elapsed, dt, () => tick(session));
    if (run === session) {
      draw();
    }
  } else if (session.needsDraw) {
    draw();
  }
}
function frame(now) {
  requestAnimationFrame(frame);
  withRunGuard((session) => render(session, now));
}

function pause(value = true) {
  if (typeof value !== 'boolean') {
    throw new TypeError('Pass true to pause or false to resume');
  }
  if (run.preview && !value) {
    toys.close();
  }
  finishAdvance(run, false);
  run.paused = value;
  lastFrameMs = performance.now();
}

function stepCount(seconds) {
  const n = Math.round(seconds / DT);
  if (!Number.isFinite(seconds) || seconds < 0 || !Number.isSafeInteger(n)) {
    throw new RangeError('Advance by a finite nonnegative number of seconds');
  }
  return n;
}

function finishAdvance(session, completed) {
  if (!session.pending) {
    return;
  }
  session.pending.resolve(completed);
  session.pending = null;
}
function advanceAsync(seconds) {
  const remaining = stepCount(seconds);
  finishAdvance(run, false);
  if (!remaining) {
    return Promise.resolve(true);
  }
  return new Promise((resolve) => {
    run.pending = { remaining, resolve };
  });
}

function advanceBy(seconds) {
  const n = stepCount(seconds);
  if (run.preview) {
    return false;
  }
  const session = run;
  finishAdvance(session, false);
  try {
    for (let i = 0; i < n && run === session; i++) {
      tick(session);
    }
    if (run === session) {
      draw();
    }
    return run === session;
  } catch (e) {
    session.fail?.(e);
    throw e;
  } finally {
    lastFrameMs = performance.now();
  }
}

function replay(events, seconds, privateRun = false) {
  if (seconds !== undefined) {
    stepCount(seconds);
  }
  if (
    !Array.isArray(events) || !events.every((e, i) =>
      Array.isArray(e) &&
      Number.isSafeInteger(e[0]) && e[0] >= (i ? events[i - 1][0] : 0) &&
      Number.isFinite(e[1]) && e[1] >= 0 && Number.isFinite(e[2]) && Number.isFinite(e[3]) &&
      [true, false, 'tap', undefined].includes(e[4]) && [0, 1, undefined].includes(e[5])
    )
  ) {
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
  if (run.paused) {
    advanceBy(seconds);
  }
  return toys.current;
}

if (debug) {
  const { workshop } = await import('./workshop.js');
  toys = workshop({
    home: () => home,
    visible: () => run,
    create,
    swap,
    geometry,
    advance: advanceBy,
    advanceAsync,
    pause,
    replay: (events, seconds) => replay(events, seconds, true),
  });
  globalThis.freeboard = {
    toys,
    // The printed console recipes in earlier editions still work.
    experiment: toys,
    get marks() {
      return structuredClone(run.traces.marks);
    },
    get pool() {
      return run.pool;
    },
    get view() {
      return view;
    },
    get record() {
      return structuredClone(run.recording);
    },
    get paused() {
      return run.paused;
    },
    replay: (events, seconds) => replay(events, seconds),
    advance: advanceBy,
    pause,
    inspect(x = 5, y = 2.5) {
      const { pool, frameTimeMs } = run;
      const k = Math.min(NY - 1, Math.max(0, Math.floor(y / DX))) * NX +
        Math.min(NX - 1, Math.max(0, Math.floor(x / DX)));
      const h = pool.h[k], u = pool.mx[k] / h, v = pool.my[k] / h;
      const du = pool.sx[k] / h, dv = pool.sy[k] / h;
      return {
        ...pool.inspect(),
        frameTime: frameTimeMs,
        h,
        u,
        v,
        surface: [surfaceVelocity(u, du), surfaceVelocity(v, dv)],
        upper: [u + du, v + dv],
        lower: [u - du, v - dv],
        localEnergy: 0.5 * (h * (u * u + v * v + du * du + dv * dv) + G * (h - REST) ** 2),
      };
    },
  };
  globalThis.addEventListener('keydown', (e) => {
    if (
      !toys.current || e.repeat || e.isComposing || e.defaultPrevented ||
      e.metaKey || e.altKey || e.ctrlKey || about.getClientRects().length
    ) {
      return;
    }
    if (
      e.composedPath().some((n) =>
        n.isContentEditable ||
        n.matches?.('input, textarea, select, [role="textbox"]')
      )
    ) {
      return;
    }
    if (e.key === 'Escape') {
      toys.close();
    } else {
      withRunGuard((session) => {
        if (!session.hooks.key) {
          return;
        }
        if (session.hooks.key(e.code)) {
          e.preventDefault();
        }
        session.needsDraw = true;
      });
    }
  }, true);
}
draw();
requestAnimationFrame(frame);
