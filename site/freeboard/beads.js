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
    vertices.push(
      radius * r * Math.cos(a),
      radius * r * Math.sin(a),
      radius * z,
      ...colour.map((c) => Math.min(1, c * light + Math.max(0, light - 1))),
      0,
    );
  };
  for (let i = 0; i < sides; i++) {
    const light = 0.85 + 0.22 * Math.cos(2 * Math.PI * i / sides);
    vertex(i, 1, -0.16, light * 0.74);
    vertex(i + 1, 1, -0.16, light * 0.74);
    vertex(i, 0.77, 0.68, light);
    vertex(i + 1, 1, -0.16, light * 0.74);
    vertex(i + 1, 0.77, 0.68, light);
    vertex(i, 0.77, 0.68, light);
    vertex(i, 0.77, 0.68, light);
    vertex(i + 1, 0.77, 0.68, light);
    vertex(0, 0, 1, 1.65);
  }
  return new Float32Array(vertices);
}

export function beadsToy({ specks = 140, ...options } = {}) {
  if (!Number.isInteger(specks) || specks < 0 || specks > 1000) {
    throw new RangeError('Choose between 0 and 1000 floating specks');
  }
  let water;
  const { couple, centres, sample, ...controls } = makeHoop(options);
  const nextRandom = random(724);
  const particles = Array.from({ length: specks }, () => ({ x: L * nextRandom(), y: W * nextRandom() }));
  const radius = Math.min(0.155, (options.width ?? 0.24) * 0.72);
  const leadMesh = cap(radius, 10, [1, 0.20, 0.09]);
  const beadMesh = cap(radius, 10, [1, 0.79, 0.14]);
  const speckMesh = cap(0.032, 4, [1, 0.48, 0.52]);
  const verticesBuffer = new Float32Array(
    centres().length * beadMesh.length + particles.length * speckMesh.length,
  );
  function mesh(pool) {
    water = pool;
    let offset = 0;
    function place(template, { x, y }) {
      const z = pool.height(x, y);
      verticesBuffer.set(template, offset);
      const end = offset + template.length;
      for (; offset < end; offset += 7) {
        verticesBuffer[offset] += x;
        verticesBuffer[offset + 1] += y;
        verticesBuffer[offset + 2] += z;
      }
    }
    centres().forEach((centre, index) => place(index === 0 ? leadMesh : beadMesh, centre));
    for (const particle of particles) {
      place(speckMesh, particle);
    }
    return verticesBuffer.subarray(0, offset);
  }
  const keys = { KeyP: controls.power, KeyF: controls.free, KeyL: controls.lock, KeyR: controls.reverse };
  return {
    readOnly: ['read', 'centres', 'sample', 'specks'],
    controls: {
      ...controls,
      centres,
      sample: (offset) => sample(water, offset),
      specks: () => particles.map((particle) => ({ ...particle })),
    },
    beforeStep(pool) {
      water = pool;
      couple(pool);
    },
    afterStep(pool) {
      let survivors = 0;
      for (const particle of particles) {
        if (move(pool, particle)) {
          particles[survivors++] = particle;
        }
      }
      particles.length = survivors;
    },
    key(code) {
      if (!Object.hasOwn(keys, code)) {
        return false;
      }
      keys[code]();
      return true;
    },
    mesh,
  };
}
