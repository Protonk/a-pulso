import { HZ, LAST, LIFT, SECOND } from './edit.js';
import { historygram } from './history.js';
import { picture } from './picture.js';
import { bottle, mass } from './bottle.js';

const el = (id) => document.getElementById(id);
const show = (id, yes) => el(id).hidden = !yes;
const write = (id, text) => el(id).textContent = text;
const pressed = (node, state) => node.setAttribute('aria-pressed', String(state));
const names = { hand: 'Hand', hand2: 'Hand 2', hoop: 'Hoop', dye: 'Dye' };
const signed = (v) => (v > 0 ? '+' : '') + v.toFixed(3) + ' mL';
const when = (t) => (t / HZ).toFixed(6) + ' s';
const preset = { tick: SECOND, contact: 'hand' };
const cells = document.querySelectorAll('[data-pair]');
const strip = historygram(el('strip'), select);
const draw = picture(el('pool'));
const worker = new Worker(new URL('./projector.js', import.meta.url), { type: 'module' });
const answers = new Map(), predictions = new Map();
let contact = 'hand', edit = null, config, frame, column = 0;
let corner = '', peak = 0, doses = [];
let pending = false, queued, loading, playing = false, animation;
const ink = bottle(el, redraw, (next) => {
  doses = next;
  write('stock', 'Replaying the dye to this tick…');
  pause();
  request(frame.tick);
});

function choice() {
  if (!edit) {
    return 'Original film';
  }
  if (corner) {
    return corner[0] + ' · ' + (edit.future === 'record' ? 'Rest of film' : 'Alone');
  }
  if (!edit.future) {
    return config.next ? 'At the choice' : 'Last push';
  }
  const action = { record: 'Recorded pushes', respond: 'Responding contacts', detach: 'Both out' };
  return action[edit.future] + (edit.finish === 'detach' ? ' · Out at 114' : '');
}

function selected() {
  return frame.pushes.find((push) => push.contact === contact);
}

function redraw() {
  if (!frame) {
    return;
  }
  const view = ink.view();
  draw({ ...frame.picture, ...view, pushes: frame.pushes, selected: selected() });
}

function readout() {
  const { tick, delta, volumes } = frame;
  write('clock', when(tick));
  write('tick', 'Tick ' + tick);
  write('deadline', 'At ' + (tick / HZ).toFixed(3) + ' s');
  show('pair', edit);
  show('solo', !edit);
  const label = choice();
  if (!edit) {
    write('volume', volumes[0].toFixed(3));
    write('badge', label);
    write('curve', 'Select a bar to inspect the cells it touches.');
    return;
  }
  const diff = delta[tick];
  write('badge', (column ? 'Removed' : 'Kept') + ' · ' + label);
  for (const [i, id] of ['kept', 'removed'].entries()) {
    pressed(el(id), i === column);
    el(id).querySelector('span').textContent = volumes[i].toFixed(3) + ' mL';
    const dye = el(id).querySelector('small');
    dye.hidden = !doses.length;
    dye.textContent = 'Dye out · ' + mass(frame.recovered[i]);
  }
  write(
    'difference',
    Math.abs(diff).toFixed(3) + (diff > 0 ? ' mL extra' : diff < 0 ? ' mL saved' : ' mL difference'),
  );
  el('difference').classList.toggle('loss', diff > 0);
  write('curve', label + ' · Removed − Kept through ' + (tick / HZ).toFixed(3) + ' s');
}

function prediction() {
  const { tick, delta } = frame;
  if (corner && tick === LAST) {
    answers.set(corner, signed(delta[tick]));
  }
  show('corners', corner);
  pressed(el('single'), !corner);
  pressed(el('four'), !!corner);
  for (const cell of cells) {
    const id = cell.dataset.pair;
    pressed(cell, id === corner);
    cell.textContent = answers.get(id) ?? (id === corner ? 'Selected' : 'Try');
    const history = id[0] === 'A' ? 'A, hand' : 'B, hand and hoop';
    const future = id[1] === 'r' ? 'rest of film' : 'alone';
    cell.setAttribute('aria-label', history + ' then ' + future + ', ' + cell.textContent);
  }
  const guess = predictions.get(corner);
  show('guess', config.stage === 'paired');
  if (config.stage !== 'paired') {
    return;
  }
  const first = delta.find((amount) => amount !== 0);
  const turn = first && delta.findIndex((amount) => Math.sign(first) * amount < 0);
  show('turn', tick === LAST && turn > 0);
  el('turn').onclick = () => select(turn - 1);
  write('guessTitle', tick === LAST ? 'At the deadline' : guess ? 'Your prediction' : 'Make a prediction');
  show('prediction', !guess && tick !== LAST);
  show('revise', guess && tick !== LAST);
  show('reveal', tick !== LAST);
  write(
    'prompt',
    guess
      ? 'You predicted ' + guess + ' by 1.50 s.'
      : tick === LAST
      ? turn > 0
        ? 'The answer changed sign. Step through it one tick at a time.'
        : 'Try another continuation from the same edit.'
      : 'By 1.50 s, will removing it spill more or less?',
  );
}

function original() {
  const push = selected(), tick = frame.tick;
  const second = contact === 'hand' && tick >= SECOND && tick < LIFT && push;
  const whole = second && el('whole').checked;
  write('selection', (whole ? 'Second stroke' : names[contact]) + ' · Tick ' + tick);
  show('extent', second);
  show('measure', push);
  write('remove', whole ? 'Remove 30 pushes' : 'Remove push');
  el('remove').disabled = !push;
  if (push) {
    const count = new Set(push.cells.map(([i]) => i)).size;
    write('measure', count + ' cells · ' + push.impulse.toFixed(5) + ' m⁴/s impulse');
    write(
      'explain',
      whole
        ? 'The highlighted bars span ticks 84–113. The hoop keeps acting in the gap.'
        : second && tick === SECOND
        ? 'The second stroke begins here. The hoop pushes first.'
        : 'The lit cells receive this push. Removing it leaves the water in place.',
    );
  } else {
    write(
      'explain',
      contact === 'dye'
        ? 'Use Contrast dye to mark the water at this tick.'
        : tick === LAST
        ? 'End of the film. Scrub back to a push to make an edit.'
        : 'No push on this row here. Select a coloured bar below the film.',
    );
  }
}

function editor() {
  const { stage, next, preview } = config;
  show('original', !edit);
  show('restore', edit);
  show('decision', stage === 'ask');
  show('atLift', stage === 'lift');
  show('rechoose', !corner && edit?.future && next);
  if (!edit) {
    original();
    return;
  }
  const bar = edit.whole ? 'Second stroke' : names[edit.contact] + ' push';
  if (stage === 'ask') {
    write('selection', 'Tick ' + next.tick + ' · ' + names[next.contact] + ' next');
    write(
      'explain',
      bar + ' removed. ' +
        (edit.whole
          ? 'How should the hoop push during the gap?'
          : next.tick === edit.tick
          ? 'Another contact acts in this same tick. Choose for both films.'
          : 'Choose how to continue both films.'),
    );
    show('respond', config.responding);
    show('detach', !edit.whole);
    el('loads').innerHTML = preview
      ? 'Hoop torque per unit density · Removed' +
        '<span>Recorded <b>' + preview.recorded.toFixed(6) + '</b></span>' +
        '<span>Responding <b>' + preview.live.toFixed(6) + '</b></span>'
      : '';
  } else if (stage === 'lift') {
    write('selection', 'Lift · Tick 114');
    write('explain', choice() + ' during the 30-push gap. Continue that way or release both pools here?');
  } else {
    write('selection', bar + ' removed');
    write(
      'explain',
      choice() + ' · ' + (edit.whole ? 'Ticks 84–113' : 'Tick ' + edit.tick) + ' · Deadline 1.50 s',
    );
    write('rechoose', 'Change continuation');
  }
}

function render() {
  const { tick, picture: { balance }, delta } = frame;
  const { limit, strips, omitted } = config;
  el('play').disabled = tick === limit && limit < LAST;
  el('prev').disabled = tick === 0;
  el('start').disabled = tick === 0;
  el('next').disabled = tick >= limit;
  el('jump').disabled = limit < SECOND;
  const preview = !edit && el('whole').checked;
  const marking = preview
    ? strips[0].slice(SECOND, LIFT).flat().filter((p) => p.contact === 'hand')
    : column
    ? omitted
    : [];
  strip({ frames: strips[column], tick, contact, limit, omitted: marking, preview, peak, doses, delta });
  readout();
  editor();
  prediction();
  ink.update({ tick, balance, doses, limit, partial: tick === limit && limit < LAST });
  redraw();
}

function fail(message) {
  pause();
  write('error', 'Stopped ' + (frame ? 'at tick ' + frame.tick : 'before launch') + '. ' + message);
  show('error', true);
  show('loading', false);
  clearTimeout(loading);
  el('desk').inert = true;
  const reset = document.createElement('button');
  reset.textContent = 'Restart';
  reset.onclick = () => location.reload();
  el('error').append(' ', reset);
}

// Coalesce drags while retaining every physics step between pictures.
function request(tick) {
  if (pending) {
    queued = tick;
    return;
  }
  pending = true;
  el('viewer').setAttribute('aria-busy', 'true');
  loading = setTimeout(() => {
    write('loading', 'Computing the water…');
    show('loading', true);
  }, 350);
  worker.postMessage({ tick, edit, column, doses });
}

worker.onmessage = ({ data }) => {
  pending = false;
  clearTimeout(loading);
  if (data.error) {
    fail(data.error);
    return;
  }
  if (data.change) {
    config = data.change;
    if (!peak) {
      peak = Math.max(...config.strips[0].flat().map((p) => p.impulse));
    }
  }
  if (queued !== undefined) {
    const next = queued;
    queued = undefined;
    request(next);
    return;
  }
  show('loading', false);
  frame = data;
  el('desk').inert = false;
  el('bottle').inert = false;
  el('desk').removeAttribute('aria-busy');
  el('viewer').removeAttribute('aria-busy');
  if (data.tick === config.limit) {
    pause();
  }
  render();
};
worker.onerror = (event) => fail(event.message || 'Check that the worker is available.');

function pause() {
  playing = false;
  cancelAnimationFrame(animation);
  el('symbol').setAttribute('d', 'M5 2L18 10L5 18Z');
  el('play').querySelector('span').textContent = 'Play';
}

function select(tick, row = contact) {
  if (!config || el('desk').hasAttribute('aria-busy')) {
    return;
  }
  pause();
  contact = row;
  el('whole').checked = false;
  request(Math.max(0, Math.min(tick, config.limit)));
}

function play() {
  if (!frame || el('play').disabled || el('desk').hasAttribute('aria-busy')) {
    return;
  }
  if (playing) {
    pause();
    return;
  }
  el('whole').checked = false;
  playing = true;
  el('symbol').setAttribute('d', 'M4 3h4v14H4zm8 0h4v14h-4Z');
  el('play').querySelector('span').textContent = 'Pause';
  if (frame.tick === config.limit) {
    request(0);
  }
  let last = performance.now();
  function advance(time) {
    if (!playing) {
      return;
    }
    if (!pending) {
      const dt = 1000 / HZ / Number(el('speed').value);
      const steps = Math.min(6, Math.floor((time - last) / dt));
      if (steps > 0) {
        request(Math.min(config.limit, frame.tick + steps));
        last = Math.max(last + dt * steps, time - dt);
      }
    }
    animation = requestAnimationFrame(advance);
  }
  animation = requestAnimationFrame(advance);
}

// Until the worker returns this cut, keep showing the last complete picture.
function branch(next, tick, view, pair = '') {
  if (!frame) {
    return;
  }
  pause();
  corner = pair;
  edit = next;
  column = view;
  el('desk').setAttribute('aria-busy', 'true');
  el('bottle').inert = true;
  el('whole').checked = false;
  request(tick);
}

function restore() {
  if (frame) {
    contact = edit?.contact ?? 'hand';
    branch(null, edit?.tick ?? SECOND, 0);
  }
}

el('remove').onclick = () => {
  if (!selected() || edit) {
    return;
  }
  const whole = el('whole').checked;
  predictions.delete('');
  branch({ tick: whole ? SECOND : frame.tick, contact, whole }, LAST, 1);
};
el('whole').onchange = () => {
  pause();
  render();
};
el('restore').onclick = restore;
el('rechoose').onclick = () => branch({ ...edit, future: null, finish: null }, LAST, 1);
for (const future of ['record', 'respond', 'detach']) {
  el(future).onclick = () => branch({ ...edit, future }, edit.whole ? LIFT : config.limit, 1);
}
el('continue').onclick = () => branch({ ...edit, finish: 'continue' }, LIFT, 1);
el('release').onclick = () => branch({ ...edit, finish: 'detach' }, LIFT, 1);

for (const [i, id] of ['kept', 'removed'].entries()) {
  el(id).onclick = () => branch(edit, frame.tick, i, corner);
}
function choose(id, tick) {
  contact = 'hand';
  const future = id[1] === 'r' ? 'record' : 'detach';
  branch({ ...preset, history: id[0], future }, tick, corner ? column : 1, id);
}
el('single').onclick = () => {
  if (corner) {
    restore();
  }
};
el('four').onclick = () => {
  if (!corner) {
    choose('Br', SECOND);
  }
};
for (const cell of cells) {
  cell.onclick = () => {
    const id = cell.dataset.pair;
    if (id !== corner) {
      choose(id, frame.tick === LAST && !answers.has(id) ? SECOND : frame.tick);
    }
  };
}
el('cover').onclick = () => {
  answers.clear();
  choose(corner, SECOND);
};
el('prediction').onsubmit = (event) => {
  event.preventDefault();
  const amount = el('amount').value;
  const magnitude = amount ? amount + ' mL ' : '';
  predictions.set(corner, magnitude + (el('direction').value === '1' ? 'more' : 'less'));
  prediction();
};
el('revise').onclick = () => {
  predictions.delete(corner);
  prediction();
};
el('reveal').onclick = () => select(LAST);
el('guide').onclick = () => {
  pause();
  el('notes').showModal();
};
el('play').onclick = play;
el('prev').onclick = () => select(frame.tick - 1);
el('next').onclick = () => select(frame.tick + 1);
el('start').onclick = () => select(0);
el('jump').onclick = () => select(SECOND, 'hand');
el('bottle').addEventListener('toggle', () => {
  pause();
  if (el('bottle').open && matchMedia('(max-width: 820px)').matches) {
    el('pool').scrollIntoView({ block: 'start' });
  }
});
globalThis.addEventListener('keydown', (e) => {
  if (
    !frame || e.defaultPrevented || el('notes').open || e.metaKey || e.altKey || e.ctrlKey ||
    e.target.matches('input,select,summary,textarea')
  ) {
    return;
  }
  if (e.key === ' ' && !e.target.closest('button')) {
    e.preventDefault();
    play();
  } else if (e.key === 'ArrowLeft' || e.key === 'ArrowRight') {
    e.preventDefault();
    select(frame.tick + (e.key === 'ArrowLeft' ? -1 : 1));
  }
});
new ResizeObserver(redraw).observe(el('pool'));
request(SECOND);
