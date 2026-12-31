// One column per tick, including the final state after the last push.
// The clock on the ruler is also the clock for doses and cumulative exits.
import { HZ } from './edit.js';

const names = { hand: 'Hand', hand2: 'Hand 2', hoop: 'Hoop', dye: 'Dye' };
const clamp = (x, low, high) => Math.max(low, Math.min(high, x));
const signed = (x) => (x > 0 ? '+' : '') + (x && Math.abs(x) < 0.01 ? x.toPrecision(2) : x.toFixed(2));
let serial = 0;

function bundles({ frames, doses = [], omitted = [], limit }) {
  const rows = {};
  for (const key of Object.keys(names)) {
    rows[key] = new Float64Array(frames.length + 1);
  }
  // At an in-tick decision the controller supplies just the prefix of
  // the frame that has already acted, e.g. the hoop before the hand.
  for (let t = 0; t <= limit; t++) {
    for (const push of frames[t] ?? []) {
      rows[push.contact][t] += push.impulse;
    }
  }
  // A scheduled dose is visible at the cut, before the next contact.
  // Later instalments of a pour are still in the future.
  const lastDose = Math.min(limit, frames.length - 1);
  for (const d of doses) {
    if (d.rate === undefined) {
      if (d.tick <= lastDose) {
        rows.dye[d.tick] += d.mg;
      }
      continue;
    }
    for (let t = 0; t <= lastDose; t++) {
      const duration = Math.min(d.until, (t + 1) / HZ) - Math.max(d.from, t / HZ);
      rows.dye[t] += d.rate * Math.max(0, duration);
    }
  }
  for (const push of omitted) {
    if (push.tick < limit || (push === omitted[0] && push.tick === limit)) {
      rows[push.contact][push.tick] = -push.impulse;
    }
  }
  if (!rows.hand2.some(Boolean)) {
    delete rows.hand2;
  }
  return rows;
}

function label(row, tick, value, preview, limit, end) {
  const when = names[row] + ', tick ' + tick + ', ' + (tick / HZ).toFixed(6) + ' seconds';
  if (tick === limit && !value) {
    return when + (limit === end ? ', end of film' : ', awaiting continuation');
  }
  if (row === 'dye') {
    return when + (value ? ', ' + value.toPrecision(5) + ' mg offered' : ', no dose');
  }
  if (!value) {
    return when + ', no push';
  }
  const note = preview ? ', selected for removal' : ', removed';
  return when + (value < 0 ? note : '') + ', impulse ' + Math.abs(value).toPrecision(6) + ' m⁴/s';
}

export function historygram(root, onSelect) {
  const id = 'history-' + ++serial + '-';
  root.classList.add('historygram');
  root.innerHTML = `
    <button type="button" class="hg-zoom" title="Expand the ticks around the playhead" disabled>Zoom</button>
    <div class="hg-axis" aria-hidden="true"></div>
    <div class="hg-grid" role="grid"
      aria-label="Pushes and doses. Left and right change tick. Up and down change row."></div>
    <div class="hg-delta" hidden>
      <div class="hg-caption">Removed − Kept <strong></strong></div>
      <div class="hg-scale"></div>
      <div class="hg-plot">
        <svg preserveAspectRatio="none" aria-hidden="true">
          <line x1="0" x2="100%"></line><path></path><circle r="3"></circle>
        </svg>
      </div>
    </div>
    <div class="hg-overlay" aria-hidden="true">
      <div class="hg-lines"></div><div class="hg-mask"></div>
      <div class="hg-cursor"></div><div class="hg-clock"></div>
    </div>`;
  const find = (selector) => root.querySelector(selector);
  const axis = find('.hg-axis'), grid = find('.hg-grid'), zoom = find('.hg-zoom');
  const chart = find('.hg-delta'), scale = find('.hg-scale'), clock = find('.hg-clock');
  const svg = find('svg'), line = find('line'), point = find('circle');
  let state, keys, active, drag, previous, selected;
  let start = 0, count = 0, width = 0, expanded = false;
  const x = (tick) => (tick - start + 0.5) * width / count;
  const position = (tick) => clamp(x(tick), 28, width - 28);
  const time = (t) => (t / HZ).toFixed(3) + ' s<b>' + t + '</b>';

  function ruler() {
    const spacing = [1, 2, 3, 6, 12, 15, 30, 60, 90, 180].find((n) => n * width / count >= 84);
    let marks = '', guides = '';
    for (let t = start; t < start + count; t++) {
      if (t % spacing !== 0) {
        continue;
      }
      marks += `<span style="left:${position(t)}px">${time(t)}</span>`;
      guides += `<i style="left:${x(t)}px"></i>`;
    }
    axis.innerHTML = marks;
    find('.hg-lines').innerHTML = guides;
  }

  function tracks(rows, end) {
    // Both contacts use the same scale for the whole film, including
    // omitted pushes. Dye has a separate scale in milligrams offered.
    const pushes = [...rows.hand, ...rows.hoop, ...(rows.hand2 ?? [])];
    const peak = Math.max(state.peak ?? 0, ...pushes.map(Math.abs));
    const dose = Math.max(...rows.dye);
    grid.innerHTML = keys.map((key) => {
      const max = key === 'dye' ? dose : peak;
      const cells = [];
      for (let t = start; t < Math.min(start + count, state.limit + 1); t++) {
        const value = rows[key][t];
        const description = label(key, t, value, state.preview, state.limit, end);
        const bar = value ? `<i style="height:${100 * Math.abs(value) / max}%"></i>` : '';
        const mark = value < 0 ? (state.preview ? 'hg-preview' : 'hg-gap') : '';
        cells.push(`<div role="gridcell" aria-label="${description}" title="${description}"
          id="${id}${key}-${t}" data-tick="${t}" class="${mark}">${bar}</div>`);
      }
      return `<div role="row" data-row="${key}">
        <div role="rowheader">${names[key]}</div>
        <div class="hg-bars" role="presentation">${cells.join('')}</div></div>`;
    }).join('');
    grid.style.setProperty('--count', count);
    root.style.setProperty('--available', clamp(x(state.limit + 0.5), 0, width) + 'px');
    selected = null;
  }

  function plot({ delta, tick, limit }) {
    chart.hidden = !delta;
    if (!delta) {
      return;
    }
    const last = Math.min(limit, delta.length - 1);
    // The input strip can be known beyond the last computed comparison.
    // Hatch that part of the graph without hiding the recorded pushes.
    find('.hg-plot').style.setProperty('--known', clamp(x(last + 0.5), 0, width) + 'px');
    const values = delta.slice(0, last + 1);
    const peak = Math.max(1, ...values.map(Math.abs));
    const top = Math.max(peak * 0.15, ...values), bottom = Math.min(-peak * 0.15, ...values);
    const y = (v) => 6 + 48 * (top - v) / (top - bottom);
    svg.setAttribute('viewBox', `0 0 ${width} 60`);
    line.setAttribute('y1', y(0));
    line.setAttribute('y2', y(0));
    let path = '';
    for (let t = start; t <= last && t < start + count; t++) {
      path += (path ? 'L' : 'M') + x(t) + ' ' + y(delta[t]);
    }
    find('path').setAttribute('d', path);
    const visible = tick <= last;
    point.style.display = visible ? '' : 'none';
    if (visible) {
      point.setAttribute('cx', x(tick));
      point.setAttribute('cy', y(delta[tick]));
    }
    find('.hg-caption strong').textContent = visible ? signed(delta[tick]) + ' mL' : '—';
    const levels = [top, bottom].filter((v) => Math.abs(y(v) - y(0)) > 14 && values.includes(v));
    scale.innerHTML = `<span style="top:${y(0)}px">0</span>` +
      levels.map((v) => `<span style="top:${y(v)}px">${signed(v)}</span>`).join('');
  }

  function update(data) {
    state = data;
    if (!width) {
      return;
    }
    if (zoom.disabled) {
      zoom.disabled = false;
      grid.tabIndex = 0;
    }
    const { frames, tick, contact, limit } = data;
    const rows = bundles(data);
    keys = Object.keys(rows);
    active = keys.includes(contact) ? contact : keys[0];
    const size = frames.length + 1;
    const length = expanded ? Math.min(size, Math.max(5, Math.floor(width / 26))) : size;
    if (length !== count || tick < start || tick >= start + length) {
      start = clamp(tick - Math.floor(length / 2), 0, size - length);
      count = length;
    }
    // Keep cells and their accessibility labels in place during playback.
    const signature = [width, start, count, limit, data.preview, data.peak, ...Object.values(rows)].join('/');
    if (previous !== signature) {
      previous = signature;
      ruler();
      tracks(rows, frames.length);
    }
    if (selected) {
      selected.removeAttribute('aria-selected');
    }
    selected = find(`#${id}${active}-${tick}`);
    selected.setAttribute('aria-selected', 'true');
    grid.setAttribute('aria-activedescendant', selected.id);
    root.style.setProperty('--playhead', x(tick) + 'px');
    clock.innerHTML = time(tick);
    clock.style.left = position(tick) + 'px';
    for (const mark of axis.children) {
      mark.hidden = Math.abs(parseFloat(mark.style.left) - position(tick)) < 58;
    }
    plot(data);
  }

  function magnify() {
    expanded = !expanded;
    zoom.textContent = expanded ? 'Fit' : 'Zoom';
    zoom.title = expanded ? 'Fit the whole film' : 'Expand the ticks around the playhead';
    update(state);
  }
  zoom.addEventListener('click', magnify);
  grid.addEventListener('keydown', (event) => {
    const { tick, limit } = state;
    const row = keys.indexOf(active);
    const moves = {
      ArrowLeft: [tick - 1, row],
      ArrowRight: [tick + 1, row],
      ArrowUp: [tick, row - 1],
      ArrowDown: [tick, row + 1],
      Home: [0, row],
      End: [limit, row],
      PageUp: [tick - 12, row],
      PageDown: [tick + 12, row],
    };
    const move = moves[event.key];
    if (move) {
      event.preventDefault();
      event.stopPropagation();
      onSelect(clamp(move[0], 0, limit), keys[clamp(move[1], 0, keys.length - 1)]);
    }
  });

  function scrub(event) {
    const offset = event.clientX - axis.getBoundingClientRect().left;
    const tick = start + clamp(Math.floor(offset / width * count), 0, count - 1);
    if (tick !== drag.tick) {
      drag.tick = tick;
      onSelect(Math.min(tick, state.limit), drag.row);
    }
  }
  root.addEventListener('pointerdown', (event) => {
    if (event.button !== 0 || !event.isPrimary || event.target === zoom || zoom.disabled) {
      return;
    }
    const row = event.target.closest('[data-row]')?.dataset.row ?? active;
    grid.focus({ preventScroll: true });
    if (event.target.closest('[role="rowheader"]')) {
      onSelect(state.tick, row);
      return;
    }
    root.setPointerCapture(event.pointerId);
    drag = { row, id: event.pointerId, x: event.clientX };
    if (event.pointerType !== 'touch') {
      scrub(event);
    }
  });
  root.addEventListener('pointermove', (event) => {
    if (event.pointerId === drag?.id && (drag.tick !== undefined || Math.abs(event.clientX - drag.x) > 5)) {
      scrub(event);
    }
  });
  root.addEventListener('pointerup', (event) => {
    if (event.pointerId !== drag?.id) {
      return;
    }
    const tap = drag.tick === undefined;
    scrub(event);
    if (!expanded && tap && width / count < 18) {
      magnify();
    }
    drag = null;
  });
  root.addEventListener('lostpointercapture', () => {
    drag = null;
  });
  grid.addEventListener('click', (event) => {
    const cell = event.target.closest('[data-tick]');
    if (event.detail === 0 && cell) {
      onSelect(Number(cell.dataset.tick), cell.closest('[data-row]').dataset.row);
    }
  });
  const resize = new ResizeObserver(() => {
    width = axis.getBoundingClientRect().width;
    if (width && state) {
      update(state);
    }
  });
  resize.observe(axis);
  width = axis.getBoundingClientRect().width;
  return update;
}
