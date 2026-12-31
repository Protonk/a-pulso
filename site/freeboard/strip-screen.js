// A separate entry into the same pool scene. No Pool.step or advection
// tick runs here. Even an observation between two renders is a direct read.
import { stripRun } from './sealed.js';
import { modeKick, sinePath } from './strip-contact.js';
import { REST, RIM, W } from './dimensions.js';
import { G } from './fluid.js';
import { Traces } from './traces.js';
import { random } from './model.js';
import { Runoff } from './runoff.js';
import { scene } from './view.js';

const byId = (id) => document.getElementById(id);
const canvas = document.querySelector('canvas');
const style = document.createElement('link');
style.rel = 'stylesheet';
style.href = './strip.css?v=1';
document.head.append(style);
document.title = 'The sealed strip · Freeboard';
document.body.classList.add('strip');
byId('hint').remove();
byId('about').innerHTML = `
  <p>One standing wave, 64 depth modes, sealed walls. Positive motion goes
  away from the ladder wall. The white tips follow the surface.</p>
  <p>At 1.63 s, try +10. Each push acts on the first mode across the
  strip. Its speed at the surface changes by 10 mm/s at mid-pool.
  Work and energy use the same scale in m³/s².</p>
  <nav><a href="./">Open pool</a>
  <a href="https://github.com/Protonk/a-pulso/blob/main/examples/freeboard/sealed.md">How it works</a></nav>`;
canvas.setAttribute('aria-label', 'Sealed strip. Press space to play or pause. Use up and down to push.');
document.body.insertAdjacentHTML(
  'beforeend',
  `
  <section class="measure" aria-label="Strip at mid-pool">
    <div class="strip-title">Sealed strip <span>·</span> mid-pool speeds in mm/s</div>
    <div class="speeds">
      <div>Surface <strong id="surface"></strong></div>
      <div>First mode <strong id="first"></strong></div>
      <div>Energy <strong id="energy"></strong></div>
    </div>
  </section>
  <section id="controls" aria-label="Wave controls">
    <div id="result" role="status"></div>
    <div class="timeline">
      <button id="play" type="button">Play</button>
      <input id="date" type="range" min="0" max="6.5" step="0.001" value="1.63" aria-label="Seconds">
      <output for="date" id="time"></output>
    </div>
    <div class="pushes">
      <button id="return" type="button">Reset to 1.63 s</button>
      <button id="back" type="button" aria-label="Push minus 10 millimetres per second">−10</button>
      <button id="forward" type="button" aria-label="Push plus 10 millimetres per second">+10</button>
      <span>mm/s</span>
    </div>
  </section>`,
);
const slider = byId('date'), play = byId('play'), result = byId('result');
const stop = Number(slider.max), target = 1.63;
let run = stripRun(), time = target, start = null, frame = 0, lost = false;
let reading = run.at(time), view;
const k = Math.PI / W;
const water = {
  runoff: new Runoff(), // dry scenery only
  height: (_x, y) => REST + reading.height * Math.cos(k * y),
  readSurface(_x, y, point) {
    point.u = 0;
    point.v = y === 0 || y === W ? 0 : reading.surface * Math.sin(k * y);
  },
};

const traces = new Traces(), rand = random(187);
// Launch each tip once, retaining its own label even at a reversal.
for (let i = 0; i < 380; i++) {
  const x = 0.15 + rand() * 9.7, y = 0.12 + rand() * (W - 0.24);
  const dx = 0.04 * (rand() - 0.5), dy = 0.02 + 0.045 * rand();
  traces.marks.push({
    a: { x: x - dx, start: y - dy },
    b: { x: x + dx, start: y + dy },
    width: 0.016,
    light: 0.35 + 0.55 * rand(),
    persistent: true,
  });
}

function signed(x, digits) {
  return (x < 0 ? '−' : '+') + Math.abs(x).toFixed(digits);
}

function show(t) {
  time = t;
  reading = run.at(time);
  for (const { a, b } of traces.marks) {
    a.y = sinePath(a.start, reading.travel);
    b.y = sinePath(b.start, reading.travel);
  }
  if (!lost) {
    view.draw(time, water, traces);
  }
  byId('time').textContent = time.toFixed(3) + ' s';
  slider.value = time;
  byId('surface').textContent = signed(1000 * reading.surface, 2);
  byId('first').textContent = signed(1000 * reading.velocity[0], 2);
  byId('energy').textContent = reading.energy.toFixed(6);
  const last = reading.last;
  const line = last
    ? 'Last push at ' + last.time.toFixed(3) + ' s · work ' + signed(last.work, 6)
    : 'Try +10 at 1.63 s. Does the wave gain energy?';
  if (result.textContent !== line) {
    result.textContent = line;
  }
}

function pause() {
  cancelAnimationFrame(frame);
  start = null;
  play.textContent = 'Play';
}
function draw(now) {
  const t = Math.max(time, Math.min(stop, (now - start) / 1000));
  show(t);
  if (time >= stop) {
    pause();
  } else {
    frame = requestAnimationFrame(draw);
  }
}
function toggle() {
  if (start !== null) {
    pause();
    return;
  }
  if (time >= stop) {
    show(0);
  }
  play.textContent = 'Pause';
  start = performance.now() - 1000 * time;
  frame = requestAnimationFrame(draw);
}

function push(change) {
  pause();
  const u = reading.velocity[0];
  const after = reading.energy + modeKick(u, change).work;
  if (after >= G * RIM ** 2 / 2) {
    result.textContent = 'This push could reach the rim. Try a smaller wave.';
    return;
  }
  run.kick(time, change);
  show(time);
}
function reset(t) {
  pause();
  run = stripRun();
  show(t);
}
function resize() {
  if (!lost) {
    view.resize(2);
    show(time);
  }
}
play.onclick = toggle;
byId('back').onclick = () => push(-0.01);
byId('forward').onclick = () => push(0.01);
byId('return').onclick = () => reset(target);
byId('return').title = 'Clear pushes and look again at 1.63 seconds';
byId('reset').onclick = () => reset(0);
slider.oninput = () => {
  pause();
  show(Number(slider.value));
};
canvas.onkeydown = (e) => {
  if (e.repeat || !['ArrowDown', 'ArrowUp', 'Space'].includes(e.code)) {
    return;
  }
  e.preventDefault();
  if (e.code === 'Space') {
    toggle();
  } else {
    push(e.code === 'ArrowDown' ? 0.01 : -0.01);
  }
};
canvas.addEventListener('webglcontextlost', (e) => {
  e.preventDefault();
  lost = true;
  pause();
});
canvas.addEventListener('webglcontextrestored', () => {
  view = scene(canvas);
  lost = false;
  resize();
});
document.addEventListener('visibilitychange', pause);
globalThis.addEventListener('resize', resize);
try {
  view = scene(canvas);
  resize();
} catch (err) {
  result.textContent = 'Freeboard needs WebGL 2.';
  throw err;
}
