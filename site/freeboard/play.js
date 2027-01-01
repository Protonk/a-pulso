import { Traces } from './traces.js';
import { scene } from './view.js';
import { Runoff, World } from './runoff.js';
import { advance, DT, Pool } from './fluid.js';
import { Contacts, sampleTime } from './contact.js';

const canvas = document.querySelector('canvas'), hint = document.querySelector('#hint');
const reset = document.querySelector('#reset'), about = document.querySelector('#about');
const options = { antialias: new URLSearchParams(location.search).get('aa') !== '0' };
let view;
try {
  view = scene(canvas, options);
} catch (error) {
  hint.textContent = 'Freeboard needs WebGL 2.';
  reset.hidden = true;
  throw error;
}

let pool = new World(), traces = new Traces();
let keyboardStroke = null, preview = null, restoreFocus = false;
let elapsed = 0, frameTimeMs = 0;
let lastFrameMs = performance.now();
let pixelRatioLimit = 2;
let contextLost = false;
const contacts = new Contacts(view, input);

function draw() {
  if (!contextLost) {
    const water = preview ?? pool;
    view.draw(water.time, water, preview ? null : traces);
  }
}

function releaseContacts() {
  for (const c of contacts.slots) {
    if (c && canvas.hasPointerCapture(c.id)) {
      canvas.releasePointerCapture(c.id);
    }
  }
  contacts.clear();
  canvas.style.cursor = '';
}

function closePreview() {
  preview = null;
  canvas.inert = false;
  hint.hidden = false;
  reset.lastChild.data = 'Reset';
  reset.title = 'Refill the pool';
  if (restoreFocus && document.activeElement === document.body) {
    canvas.focus({ preventScroll: true });
  }
  lastFrameMs = performance.now();
  draw();
}

// Copy only what the renderer reads. No contact, clock or tracer is
// advanced while another two-layer pool borrows the display.
export function showSnapshot(source) {
  if (!(source instanceof Pool) || source.extra) {
    throw new TypeError('Choose a two-layer pool.');
  }
  const copy = new Pool(source.crest, source.tickSeconds);
  for (const key of ['h', 'mx', 'my', 'sx', 'sy']) {
    copy[key].set(source[key]);
  }
  copy.tick = source.tick;
  copy.runoff = source.runoff ? structuredClone(source.runoff) : new Runoff();
  if (!preview) {
    restoreFocus = document.activeElement === canvas;
    releaseContacts();
  }
  preview = copy;
  canvas.inert = true;
  hint.hidden = true;
  reset.lastChild.data = 'Close preview';
  reset.title = 'Return to the pool';
  draw();
  return {
    close() {
      if (preview !== copy) {
        return false;
      }
      closePreview();
      return true;
    },
  };
}

globalThis.addEventListener('keydown', (event) => {
  if (preview && event.key === 'Escape' && !about.getClientRects().length) {
    closePreview();
  }
});
reset.onclick = () => {
  if (preview) {
    closePreview();
    return;
  }
  releaseContacts();
  pool = new World();
  traces = new Traces();
  keyboardStroke = null;
  elapsed = 0;
  frameTimeMs = 0;
  lastFrameMs = performance.now();
  hint.style.opacity = 1;
  draw();
};

function input(t, x, y, action, slot = 0) {
  pool.hand.feed(t, x, y, action, slot);
}
function pointerSample(e) {
  const eventTimeMs = e.timeStamp > 1e10 ? performance.now() : e.timeStamp;
  return [
    e.pointerId,
    sampleTime(pool.time, elapsed, lastFrameMs, eventTimeMs),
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
  keyboardStroke = null;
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
  input(pool.time, 5 - dx, 2.5 - dy, true);
  keyboardStroke = { start: pool.time, dx, dy };
});

function tick() {
  if (keyboardStroke) {
    const { start, dx, dy } = keyboardStroke;
    const f = Math.min(1, (pool.time + DT - start) / 0.38);
    input(start + 0.38 * f, 5 + (2 * f - 1) * dx, 2.5 + (2 * f - 1) * dy, false);
    if (f === 1) {
      keyboardStroke = null;
    }
  }
  pool.step(traces);
  traces.illuminate(pool);
  if (pool.hand.totalImpulse > 0 && hint.style.opacity !== '0') {
    hint.style.opacity = 0;
  }
}

function resize() {
  contacts.clear();
  if (!contextLost) {
    view.resize(pixelRatioLimit);
  }
  draw();
}
globalThis.addEventListener('resize', resize);
document.addEventListener('visibilitychange', () => {
  lastFrameMs = performance.now();
  releaseContacts();
  keyboardStroke = null;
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

function frame(now) {
  requestAnimationFrame(frame);
  const dt = Math.max(0, (now - lastFrameMs) * 0.001);
  lastFrameMs = now;
  if (document.hidden || contextLost || preview) {
    return;
  }
  frameTimeMs = frameTimeMs * 0.94 + 0.06 * dt * 1000;
  if (frameTimeMs > 28 && pixelRatioLimit > 1 && pool.time > 1 && devicePixelRatio > 1) {
    pixelRatioLimit = Math.max(1, pixelRatioLimit - 0.5);
    view.resize(pixelRatioLimit);
    frameTimeMs = 16;
  }
  elapsed = advance(elapsed, dt, tick);
  draw();
}

draw();
requestAnimationFrame(frame);
