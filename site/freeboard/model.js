import { BASE as B, CREST as H, DROP, L, REST, RIM as R, W } from './dimensions.js';

const { cos, sin, PI } = Math;
export function random(seed) {
  return () => ((seed = (Math.imul(1664525, seed) + 1013904223) >>> 0) / 4294967296);
}

// Interleaved positions, sRGB (or material parameters) and material index.
export class Mesh {
  constructor() {
    this.data = [];
  }
  quad(a, b, c, d, colour, kind = 0) {
    for (const p of [a, b, c, a, c, d]) {
      this.data.push(...p, ...colour, kind);
    }
  }
  box(x, y, z, l, w, h, colour, kind = 0) {
    const a = [x, y, z], b = [x + l, y, z], c = [x + l, y + w, z], d = [x, y + w, z];
    const e = [x, y, z + h], f = [x + l, y, z + h], g = [x + l, y + w, z + h], k = [x, y + w, z + h];
    const face = (p, q, r, s, m) => this.quad(p, q, r, s, colour.map((v) => v * m), kind);
    if (kind !== 2) {
      face(e, f, g, k, 1);
    }
    face(a, b, f, e, 0.77);
    face(b, c, g, f, 0.69);
    face(c, d, k, g, 0.92);
    face(d, a, e, k, 0.85);
  }
}

function ladder(mesh, x) {
  // The two bent rails have a chrome finish, with foot plates on the coping.
  const path = [[0.32, 0.34], [0.32, H + 0.36]];
  for (let i = 1; i <= 12; i++) {
    const t = i * PI / 12;
    path.push([0.075 + 0.245 * cos(t), H + 0.36 + 0.245 * sin(t)]);
  }
  path.push([-0.17, H + 0.02 - DROP / 2]);
  function tube(points, r) {
    const loops = points.map(([y, z], j) => {
      const [a, b] = points[Math.max(0, j - 1)], [c, d] = points[Math.min(points.length - 1, j + 1)];
      const tilt = Math.atan2(d - b, c - a);
      return Array.from({ length: 13 }, (_, i) => {
        const t = i * PI / 6;
        return [x + r * cos(t), y - r * sin(t) * sin(tilt), z + r * sin(t) * cos(tilt)];
      });
    });
    for (let j = 1; j < loops.length; j++) {
      for (let k = 0; k < 12; k++) {
        const a = loops[j - 1], b = loops[j];
        mesh.quad(a[k], a[k + 1], b[k + 1], b[k], [1, 1, 1], 4);
      }
    }
  }
  tube(path, 0.037);
  tube([[-0.17, H - 0.011], [-0.17, H + 0.038 - DROP / 2]], 0.087);
  mesh.box(x - 0.05, 0.27, 0.31, 0.1, 0.10, 0.075, [0.13, 0.21, 0.27]);
}

function coping(mesh) {
  const rand = random(571);
  for (let side = 0; side < 4; side++) {
    const length = side % 2 ? W : L, n = length * 2;
    // Miter the four corner joints. Small bevels catch the light on both lips.
    const point = (x, d, z) => {
      const a = x < 0 ? -d : x > length ? length + d : x;
      return [[a, -d, z], [L + d, a, z], [L - a, W + d, z], [-d, W - a, z]][side];
    };
    for (let i = 0; i < n; i++) {
      const left = i === 0 ? -1 : i * 0.5, right = i === n - 1 ? length + 1 : (i + 1) * 0.5;
      const stone = 0.97 + 0.03 * rand();
      const top = H;
      const face = (d, z, e, w, c, gap = 0.006) => {
        const p = (t, y, h) => {
          const a = point(t, y, h - DROP * y / R), f = t === left ? gap : -gap;
          a[0] += [f, 0, -f, 0][side];
          a[1] += [0, f, 0, -f][side];
          return a;
        };
        mesh.quad(p(left, d, z), p(right, d, z), p(right, e, w), p(left, e, w), c.map((v) => v * stone));
      };
      face(0, H - 0.01, R, H - 0.01, [0.68, 0.69, 0.65], 0);
      face(R - 0.001, H - 0.01, R - 0.001, H - 0.13, [0.57, 0.59, 0.59], 0);
      face(0.017, top, R - 0.022, top, [1.03, 1.015, 0.965]);
      face(0, H - 0.02, 0.017, top, [0.9, 0.92, 0.87]);
      face(0, H - 0.125, 0, H - 0.02, [0.74, 0.79, 0.79]);
      face(R - 0.022, top, R, H - 0.02, [1, 0.99, 0.92]);
      face(R, H - 0.02, R, H - 0.12, side === 1 ? [0.77, 0.77, 0.73] : [0.96, 0.94, 0.875]);
      face(R, H - 0.12, R - 0.016, H - 0.133, [0.7, 0.69, 0.65]);
    }
  }
}

export function pool() {
  const m = new Mesh();
  m.quad([-100, -100, 0], [100, -100, 0], [100, 100, 0], [-100, 100, 0], [0, 0, 0], 1);
  m.box(-B, -B, 0.015, L + 2 * B, W + 2 * B, H - 0.14, [1, 1, 1], 2);

  m.box(-B + 0.05, -B + 0.05, 0, L + 2 * B - 0.10, W + 2 * B - 0.10, 0.065, [0.28, 0.35, 0.38]);
  m.quad([0, 0, 0.07], [L, 0, 0.07], [L, W, 0.07], [0, W, 0.07], [1, 1, 1], 3);
  for (const [a, b] of [[[0, 0], [L, 0]], [[L, 0], [L, W]], [[L, W], [0, W]], [[0, W], [0, 0]]]) {
    m.quad([...a, 0.07], [...b, 0.07], [...b, H - 0.1], [...a, H - 0.1], [1, 1, 1], 3);
  }
  coping(m);
  for (const x of [1.68, 2.40]) {
    ladder(m, x);
  }
  for (let i = 0; i < 4; i++) {
    const z = H - 0.18 - i * 0.26;
    m.box(1.67, 0.25, z, 0.74, 0.14, 0.05, [0.78, 0.85, 0.87]);
    for (let j = 0; j < 3; j++) {
      m.box(1.71, 0.27 + j * 0.045, z + 0.05, 0.66, 0.013, 0.004, [0.30, 0.42, 0.47]);
    }
  }
  // Ceramic depth numerals on the same slope as the deck.
  const glyph = {
    '0': ['111', '101', '101', '101', '111'],
    '1': ['010', '110', '010', '010', '111'],
    '2': ['111', '001', '111', '100', '111'],
    '3': ['111', '001', '111', '001', '111'],
    '4': ['101', '101', '111', '001', '001'],
    '5': ['111', '100', '111', '001', '111'],
    '6': ['111', '100', '111', '101', '111'],
    '7': ['111', '001', '001', '010', '010'],
    '8': ['111', '101', '111', '101', '111'],
    '9': ['111', '101', '111', '001', '111'],
    '.': ['0', '0', '0', '0', '1'],
    M: ['00000', '10101', '11111', '10101', '10101'],
  };
  const label = REST.toFixed(2) + 'M';
  for (let i = 0; i < 5; i++) {
    const row = Array.from(label, (ch) => glyph[ch][i]).join('0');
    for (let j = 0; j < row.length; j++) {
      if (row[j] === '1') {
        const d = 0.095 + i * 0.028;
        m.box(8.49 + j * 0.028, W + d, H - DROP * d / R, 0.028, 0.028, 0.002, [0.06, 0.2, 0.32]);
      }
    }
  }
  // Recessed filter grille on the end wall.
  m.box(L + B, 3.10, 0.36, 0.014, 0.62, 0.32, [0.85, 0.9, 0.87]);
  m.box(L + B + 0.014, 3.15, 0.402, 0.012, 0.52, 0.239, [0.23, 0.36, 0.4]);
  for (let i = 0; i < 5; i++) {
    m.box(L + B + 0.03, 3.15, 0.42 + 0.044 * i, 0.012, 0.52, 0.014, [0.84, 0.9, 0.88]);
  }
  return m;
}

export function buoy() {
  const m = new Mesh();
  const point = (i, j, r = 0.098) => {
    const a = i * PI / 16, b = j * PI / 4;
    return [(0.355 + r * cos(b)) * cos(a), (0.355 + r * cos(b)) * sin(a), r * sin(b)];
  };
  for (let i = 0; i < 32; i++) {
    for (let j = 0; j < 8; j++) {
      const light = 0.76 + 0.21 * sin((j + 0.5) * PI / 4) +
        0.1 * cos((i + 0.5) * PI / 16 + 2) * cos((j + 0.5) * PI / 4);
      const col = (i % 8 < 3 ? [1.14, 1.1, 1.02] : [1.1, 0.17, 0.115]).map((x) => x * light);
      m.quad(point(i, j), point(i + 1, j), point(i + 1, j + 1), point(i, j + 1), col);
    }
  }
  return m;
}
