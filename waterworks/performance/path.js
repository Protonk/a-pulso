// A forward check on the fixed first spill. Each pair names a face
// move (+ along the sweep, . wait) and the half *after* equalization.
// All eight upper launches meet at upper address 11901 after sweep 3.
import { DX, firstLane, NX, NY } from '../../site/freeboard/fluid.js';
import { firstSpill } from './history.js';

const starts = [
  [11515, '+L +U +L +U'],
  [11516, '+L .U +L +U'],
  [11707, '+L +U .L +U'],
  [11708, '+L .U .L +U'],
  [11709, '+L .U .L .U'],
  [11899, '.L +U .L +U'],
  [11900, '.L .U .L +U'],
  [11901, '.L .U .L .U'],
];
const tail = '+L +U .L .L .U +L .L +U +U .U .L .U';
const cells = NX * NY;

function positive(fraction, where) {
  if (!(fraction > 0 && fraction <= 1)) {
    throw new Error('Missing positive edge at ' + where);
  }
  return fraction;
}

// Follow a single term, never summing paths or injecting tracer.
export function paths(history) {
  return starts.map(([start, prefix]) => {
    const steps = [];
    let from = start, product = 1;
    for (const [i, code] of (prefix + ' ' + tail).split(' ').entries()) {
      const { stride, face, exchange } = history[i];
      const left = Math.max(0, -face[from - stride]), right = Math.max(0, face[from]);
      const wait = code[0] === '.';
      const travel = positive(wait ? 1 - (left + right) : right, 'sweep ' + i);
      const via = wait ? from : from + stride;
      const cell = via % cells, to = code[1] === 'L' ? cell + cells : cell;
      const change = Math.max(0, via < cells ? exchange[cell] : -exchange[cell]);
      const vertical = positive(via === to ? 1 - change : change, 'exchange ' + i);
      steps.push({ from, via, to, code, travel, vertical });
      product *= travel * vertical;
      from = to;
    }
    // The three outlets are on the right wall, one face per upper cell.
    const exit = history[steps.length].exits.find(({ cell }) => cell === from);
    if (!exit || from >= cells || from % NX !== NX - 1) {
      throw new Error('Path misses the upper send');
    }
    const send = positive(exit.selected / (exit.depth * (DX * DX) / 2), 'send');
    const face = firstLane(1) + Math.floor(from / NX);
    return { start, steps, face, send, fraction: product * send };
  });
}

if (import.meta.main) {
  const routes = paths(firstSpill());
  console.log('Upper launches', routes.map((route) => route.start).join(', '));
  const { steps, face, send, fraction } = routes[0];
  const switches = steps.filter(({ via, to }) => via !== to).length;
  console.log('One term with', switches, 'switches. Lower addresses add', cells, 'to the upper address.');
  console.log('+ advances to via, . waits. U or L names the receiving half after equalization.');
  console.log('Sweep  move   from    via     to    travel fraction    vertical fraction');
  for (const [i, step] of steps.entries()) {
    const { code, from, via, to, travel, vertical } = step;
    console.log(String(i).padStart(5), '  ' + code, ' ', from, via, to, ' ', travel, vertical);
  }
  console.log('Upper send at face', face, 'with fraction', send);
  console.log('Rounded product of all 33 fractions', fraction);
}
