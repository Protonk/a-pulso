// node examples/freeboard/crests.mjs
// Separate a change in the picture from a change in the water.
import assert from 'node:assert/strict';
import { surfaceVelocity } from '../../site/motion.js';
import { DX, NX, NY, Pool } from '../../site/freeboard/fluid.js';
import { REST } from '../../site/freeboard/dimensions.js';
import { surface } from '../../site/freeboard/view.js';
import { waterHeight } from '../../site/freeboard/contact.js';

const coarse = surface(48, 24, 'short', false), live = surface(), fine = surface(96, 48, 'short', false);
const centre = (i) => (i + 0.5) * DX;
const height = (data, i, j) => {
  const z = waterHeight(data, centre(i), centre(j), 0, 0);
  assert.notEqual(z, null);
  return z;
};

// The two hands share the ordinary reserve. Prescribe their paths in
// metres so changing the triangles cannot also change the push.
const p = new Pool();
p.hand.feed(0, 5, 0.72, true, 0);
p.hand.feed(0.2, 5, 2, false, 0);
p.hand.feed(0, 5, 4.28, true, 1);
p.hand.feed(0.2, 5, 3, false, 1);
// The GPU and the hand must see the same triangles on successive frames.
const indexed = surface(48, 24, 'short', true, true);
assert.ok(indexed.indices instanceof Uint16Array);
for (const tick of [42, 43]) {
  while (p.tick < tick) {
    p.step();
  }
  const vertices = indexed(p.time, p), expected = live(p.time, p);
  const expanded = new Float32Array(indexed.indices.length * 7);
  for (const [i, index] of indexed.indices.entries()) {
    expanded.set(vertices.subarray(index * 7, index * 7 + 7), i * 7);
  }
  assert.deepEqual(expanded, expected);
  assert.deepEqual(indexed.expanded(), expected);
}
const k = p.h.indexOf(Math.max(...p.h));
const drawn = (mesh) => height(mesh(p.time, p), k % NX, Math.floor(k / NX));
console.log(
  'Rise at the highest cell at tick 43 (m). Cell, coarse, live, finer',
  p.h[k] - REST,
  drawn(coarse) - REST,
  drawn(live) - REST,
  drawn(fine) - REST,
);

assert.ok(Math.abs(drawn(live) - p.h[k]) < Math.abs(drawn(coarse) - p.h[k]));
while (p.tick < 67) {
  p.step();
}
const j = 36 * NX + 93;
const m = p.my[j] / p.h[j], s = p.sy[j] / p.h[j], v = surfaceVelocity(m, s);
const slope = (p.h[j + NX] - p.h[j - NX]) / (2 * DX);
console.log('Back of the wave at tick 67, cell (93,36)', {
  rise: p.h[j] - REST,
  slope,
  mean: m,
  upper: m + s,
  lower: m - s,
  surface: v,
});
// In the direction of the bulk (-y), Water.Surface.return_iff applies.
assert.ok(p.h[j] > REST && slope < 0 && 0 < -(m + s) && Math.SQRT2 * -(m + s) < -m);
assert.ok(m + s < 0 && m - s < 0 && v > 0);

// A separate resolution probe. Seed a one-millimetre ripple at zero
// velocity. Project heights at all cell centres back onto the initial
// cosine. Sample both meshes before taking a single physics step.
function probe(cycles) {
  const pool = new Pool(),
    wave = Array.from({ length: NX }, (_, i) => Math.cos(2 * Math.PI * cycles * (i + 0.5) / NX));
  for (let k = 0; k < pool.h.length; k++) {
    pool.h[k] += 0.001 * wave[k % NX];
  }
  function coefficient(sample) {
    let sum = 0;
    for (let j = 0; j < NY; j++) {
      for (let i = 0; i < NX; i++) {
        sum += wave[i] * (sample(i, j) - REST);
      }
    }
    return 2 * sum / (NX * NY);
  }
  const fluid = () => coefficient((i, j) => pool.h[j * NX + i]);
  const initial = fluid();
  const projected = [coarse, live, fine].map((mesh) => {
    const data = mesh(0, pool);
    return coefficient((i, j) => height(data, i, j)) / initial;
  });
  pool.step();
  const step = fluid() / initial;
  console.log(
    'Wavelength (m), initial fraction in each picture, one tick in the water',
    NX * DX / cycles,
    ...projected,
    step,
  );
  return { projected, step };
}
const long = probe(8), short = probe(32);
assert.ok(short.projected[0] < short.projected[2] && short.projected[1] < long.projected[1]);
assert.ok(short.step < long.step);
