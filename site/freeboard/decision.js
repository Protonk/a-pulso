// Two taps. Measure a resting cell before the x sweep of tick four.
import { DT, DX, G, NX, NY, Pool } from './fluid.js';
import { fork, station } from './station.js';

const i = 97, j = 49, centre = i + NX * j;
const probe = station(i, j, 'x');

function observe(pool, k) {
  const h = pool.h[k], m = pool.mx[k], s = pool.sx[k];
  return { h, upper: Math.abs(m + s) / h, lower: Math.abs(m - s) / h };
}

// Water.Face.normal_eq. Fit the profile anew for each choice of signs.
function normalFluxes({ h, upper, lower }, depth) {
  const speed = Math.max(Math.sqrt(G * depth), Math.max(upper, lower) + Math.sqrt(G * h));
  const pressure = G * (depth * depth + h * h) / 2;
  return [[upper, lower], [upper, -lower], [-upper, lower], [-upper, -lower]].map(([u, v]) => {
    const m = h * (u + v) / 2, s = h * (u - v) / 2;
    return (Pool.normalStress(h, m, s).mean + pressure + speed * m) / 2;
  });
}

export function twoTaps(left = 0, right = 2) {
  const pool = new Pool();
  for (const [slot, offset] of [left, right].entries()) {
    const row = j + offset;
    if (!Number.isInteger(offset) || row < 0 || row >= NY) {
      throw new RangeError('Tap offsets must select rows inside the pool');
    }
    const x = (i + 0.5 + (slot ? 8 : -8)) * DX, y = (row + 0.5) * DX;
    pool.hand.feed(0, x, y, true, slot);
    pool.hand.feed(0, x, y, 'tap', slot);
  }
  for (let t = 0; t < 3; t++) {
    pool.step();
  }

  const records = [observe(pool, centre - 1), observe(pool, centre + 1)].sort((a, b) =>
    a.h - b.h || a.upper - b.upper || a.lower - b.lower
  );
  const [a, b] = records.map((face) => normalFluxes(face, pool.h[centre]));
  const candidates = [];
  for (const x of a) {
    for (const y of b) {
      candidates.push(DT / DX * (x - y), DT / DX * (y - x));
    }
  }

  // Every reading starts from the same three ticks. With an x velocity,
  // turn both layers of the next row at constant speed towards this row.
  function snapshot(x) {
    const copy = fork(pool);
    if (x !== undefined) {
      if (!Number.isFinite(x) || Math.abs(x) > 0.25) {
        throw new RangeError('Neighbour x velocity must lie between -0.25 and 0.25 m/s');
      }
      const k = centre + NX;
      copy.mx[k] = x * copy.h[k];
      copy.my[k] = -Math.sqrt(0.125 - x * x) * copy.h[k];
      copy.sx[k] = 0;
      copy.sy[k] = 0;
    }
    return copy;
  }

  function read(x) {
    const copy = snapshot(x);
    let momentum;
    copy.step({
      afterTransport(p, dt) {
        if (dt !== DT || momentum !== undefined) {
          throw new Error('The prediction assumes a single accepted substep');
        }
        momentum = p.stage.mx[centre];
      },
    });
    const surface = probe.read(copy).surface;
    copy.step();
    return { momentum, surface, next: probe.read(copy).surface };
  }

  return { records, candidates, snapshot, read };
}
