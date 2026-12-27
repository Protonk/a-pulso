import { makeHoop } from './hoop.js';
import { L, W } from './dimensions.js';
import { move } from './traces.js';
import { random } from './model.js';

// Faceted caps with a bright crown. Material 0 uses the supplied RGB.
// Precompute a bead once and translate it onto the moving surface.
function cap(radius, sides, colour) {
  const vertices = [];
  const vertex = (i, r, z, light) => {
    const a = 2 * Math.PI * i / sides;
    vertices.push(radius * r * Math.cos(a), radius * r * Math.sin(a), radius * z,
      ...colour.map(c => Math.min(1, c * light + Math.max(0, light - 1))), 0);
  };
  for (let i = 0; i < sides; i++) {
    const light = .85 + .22 * Math.cos(2 * Math.PI * i / sides);
    vertex(i, 1, -.16, light * .74);
    vertex(i + 1, 1, -.16, light * .74);
    vertex(i, .77, .68, light);
    vertex(i + 1, 1, -.16, light * .74);
    vertex(i + 1, .77, .68, light);
    vertex(i, .77, .68, light);
    vertex(i, .77, .68, light);
    vertex(i + 1, .77, .68, light);
    vertex(0, 0, 1, 1.65);
  }
  return new Float32Array(vertices);
}

export function beadsToy({ specks = 140, ...options } = {}) {
  let water;
  if (!Number.isInteger(specks) || specks < 0 || specks > 1000) {
    throw new RangeError('Choose between 0 and 1000 floating specks');
  }
  const { couple, centres, sample, ...controls } = makeHoop(options);
  const rand = random(724);
  const dots = Array.from({ length: specks }, () => ({ x: L * rand(), y: W * rand() }));
  const size = Math.min(.155, (options.width ?? .24) * .72);
  const first = cap(size, 10, [1, .20, .09]);
  const bead = cap(size, 10, [1, .79, .14]);
  const dot = cap(.032, 4, [1, .48, .52]);
  const data = new Float32Array(centres().length * bead.length + dots.length * dot.length);
  function mesh(pool) {
    water = pool;
    let offset = 0;
    function place(template, { x, y }) {
      const z = pool.height(x, y);
      data.set(template, offset);
      const end = offset + template.length;
      for (; offset < end; offset += 7) {
        data[offset] += x;
        data[offset + 1] += y;
        data[offset + 2] += z;
      }
    }
    centres().forEach((c, i) => place(i ? bead : first, c));
    for (const d of dots) place(dot, d);
    return data.subarray(0, offset);
  }
  const keys = { KeyP: controls.power, KeyF: controls.free, KeyL: controls.lock, KeyR: controls.reverse };
  return {
    readOnly: ['read', 'centres', 'sample', 'specks'],
    controls: { ...controls, centres, sample: offset => sample(water, offset),
      specks: () => dots.map(d => ({ ...d })) },
    beforeStep(pool) {
      water = pool;
      couple(pool);
    },
    afterStep(pool) {
      let n = 0;
      for (const d of dots) if (move(pool, d)) dots[n++] = d;
      dots.length = n;
    },
    key(code) {
      if (!Object.hasOwn(keys, code)) return false;
      keys[code]();
      return true;
    },
    mesh,
  };
}
