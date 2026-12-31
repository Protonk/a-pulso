import { DX, NX, NY } from '../freeboard/fluid.js';
import { HZ, LAST } from './edit.js';
import { DYE_LIMIT } from './picture.js';

const centre = (i) => (i + 0.5) * DX;
const clamp = (v, max) => Math.min(max, Math.max(0, v));
const pourTicks = 12;
const corner = { x: 9.85, y: 4.85 };

export function mass(mg) {
  if (mg > 0 && mg < 0.000001) {
    return '<0.001 µg';
  }
  if (mg > 0 && mg < 0.01) {
    return Number((1000 * mg).toPrecision(6)) + ' µg';
  }
  return Number(mg.toPrecision(5)) + ' mg';
}

export function bottle(el, redraw, onChange) {
  const panel = el('bottle'), pool = el('pool'), layer = el('layer'), radius = el('radius');
  const drop = el('drop'), pour = el('pour'), undo = el('undo'), clear = el('clear');
  const position = el('position'), desk = el('desk');
  const hint = panel.querySelector('p'), directions = hint.textContent;
  let { x, y } = corner;
  let doses = [], tick = LAST, waiting = false;
  position.setAttribute('aria-live', 'polite');
  el('count').title = 'Doses scheduled across the film';

  function controls() {
    const busy = desk.hasAttribute('aria-busy');
    drop.disabled = busy || waiting || tick >= LAST;
    pour.disabled = drop.disabled || tick + pourTicks > LAST;
    undo.disabled = clear.disabled = busy || !doses.length;
  }
  new MutationObserver(controls).observe(desk, { attributes: true, attributeFilter: ['aria-busy'] });
  controls();

  function view() {
    const aim = panel.open && radius.validity.valid ? { x, y, radius: radius.valueAsNumber / 100 } : null;
    return { aim, layer: layer.value };
  }

  function describe() {
    position.textContent = 'x ' + x.toFixed(3) + ' m · y ' + y.toFixed(3) + ' m';
    el('high').textContent = DYE_LIMIT.toFixed(3) + ' mg/L · ' + layer.value;
  }
  describe();
  function aim() {
    describe();
    redraw();
  }
  panel.addEventListener('toggle', () => {
    pool.classList.toggle('aim', panel.open);
    pool.tabIndex = panel.open ? 0 : -1;
    if (panel.open) {
      pool.setAttribute('aria-describedby', 'position');
    } else {
      pool.removeAttribute('aria-describedby');
    }
    aim();
  });
  layer.addEventListener('change', aim);
  radius.addEventListener('input', aim);
  el('corner').addEventListener('click', () => {
    ({ x, y } = corner);
    aim();
  });
  el('center').addEventListener('click', () => {
    x = centre(191);
    y = centre(65);
    aim();
  });
  pool.addEventListener('pointerup', (event) => {
    if (!panel.open || !event.isPrimary || event.button !== 0) {
      return;
    }
    const box = pool.getBoundingClientRect();
    x = clamp((event.clientX - box.left) / box.width, 1) * NX * DX;
    y = clamp((event.clientY - box.top) / box.height, 1) * NY * DX;
    aim();
  });
  pool.addEventListener('keydown', (event) => {
    if (!panel.open || !['ArrowLeft', 'ArrowRight', 'ArrowUp', 'ArrowDown'].includes(event.key)) {
      return;
    }
    event.preventDefault();
    event.stopPropagation();
    const step = event.key === 'ArrowLeft' || event.key === 'ArrowUp' ? -1 : 1;
    if (event.key === 'ArrowLeft' || event.key === 'ArrowRight') {
      x = centre(clamp(Math.floor(x / DX) + step, NX - 1));
    } else {
      y = centre(clamp(Math.floor(y / DX) + step, NY - 1));
    }
    aim();
  });

  function schedule(next) {
    if (next.length !== doses.length) {
      el('count').textContent = next.length ? next.length + (next.length === 1 ? ' dose' : ' doses') : '';
      el('scale').hidden = !next.length;
    }
    doses = next;
    controls();
  }
  function change(next) {
    // A second click can arrive before the worker paints the first.
    schedule(next);
    onChange(next);
  }
  undo.addEventListener('click', () => change(doses.slice(0, -1)));
  clear.addEventListener('click', () => change([]));
  el('place').addEventListener('submit', (event) => {
    event.preventDefault();
    const pouring = event.submitter === pour;
    if (!panel.open || drop.disabled || (pouring && pour.disabled)) {
      return;
    }
    const mg = el('mg').valueAsNumber;
    const timing = pouring
      ? { from: tick / HZ, until: (tick + pourTicks) / HZ, rate: mg * 10 }
      : { tick, mg };
    change([...doses, { ...view().aim, layer: layer.value, ...timing }]);
  });

  function update(frame) {
    tick = frame.tick;
    waiting = tick === frame.limit && (frame.limit < LAST || frame.partial);
    schedule(frame.doses);
    const { offered, delivered, retained, remaining, escaped } = frame.balance;
    let guide = directions;
    if (waiting) {
      guide = 'Choose a continuation or move to an earlier tick to add dye.';
    } else if (tick === LAST) {
      guide = 'The film has ended. Move to an earlier tick to add dye.';
    } else if (tick + pourTicks > LAST) {
      guide = 'You can still add a drop. A pour must start by tick ' + (LAST - pourTicks) + '.';
    }
    if (guide !== hint.textContent) {
      hint.textContent = guide;
    }
    el('stock').textContent = [
      'Tick ' + tick + ' · ' + (tick / HZ).toFixed(3) + ' s · Both layers',
      'Offered ' + mass(offered) + ' · Left in bottle ' + mass(retained),
      'Delivered ' + mass(delivered),
      'In pool ' + mass(remaining) + ' · Over rim ' + mass(escaped),
    ].join('\n');
  }
  return { view, update };
}
