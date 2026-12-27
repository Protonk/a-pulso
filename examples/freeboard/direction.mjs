// Two flat pools. Same speed at every depth in every isolated column.
// Run with node examples/freeboard/direction.mjs from the repository root.
import assert from 'node:assert/strict';
import { DX, G, NX, NY, Pool } from '../../site/freeboard/fluid.js';
import { REST, W } from '../../site/freeboard/dimensions.js';

// Zero mean. Each upper current is opposed by its lower current.
// The minus field circulates, the plus field is a gradient.
function release(n, sign) {
  const pool = new Pool(), k = n * Math.PI / W;
  for (let j = 0; j < NY; j++) {
    for (let i = 0; i < NX; i++) {
      const cell = i + j * NX, x = k * (i + 0.5) * DX, y = k * (j + 0.5) * DX;
      pool.sx[cell] = REST * 0.05 * Math.sin(x) * Math.cos(y);
      pool.sy[cell] = REST * 0.05 * sign * Math.cos(x) * Math.sin(y);
    }
  }
  return pool;
}

function read(pool) {
  const initial = pool.inspect().shearEnergy;
  while (pool.time < 1) {
    pool.step();
  }
  assert.equal(pool.escaped, 0);
  let elevation = 0, motion = 0;
  for (let i = 0; i < pool.h.length; i++) {
    elevation += (pool.h[i] - REST) ** 2;
    motion += (pool.mx[i] ** 2 + pool.my[i] ** 2) / pool.h[i] ** 2;
  }
  const height = 1000 * Math.sqrt(elevation / pool.h.length);
  const speed = 1000 * Math.sqrt(motion / pool.h.length);
  // Weight both velocity fields by the common resting depth.
  const ratio = Math.sqrt(0.5 * DX ** 2 * (G * elevation + REST * motion) / initial);
  console.log(height.toFixed(3), speed.toFixed(3), ratio.toFixed(4));
  return { height, speed, ratio };
}

console.log('After 1 s. RMS elevation (mm), RMS mean speed (mm/s), response ratio');
for (const n of [1, 2]) {
  const minus = release(n, -1), plus = release(n, 1);
  assert.deepEqual(minus.sx, plus.sx);
  assert.deepEqual(minus.sy, plus.sy.map((s) => -s));
  console.log('n =', n, 'circulation then gradient');
  const a = read(minus), b = read(plus);
  assert.ok(a.height < b.height && a.speed > b.speed);
  if (n === 2) {
    assert.ok(a.ratio > 6 * b.ratio);
  }
}
