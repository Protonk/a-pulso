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
    for (const p of [a, b, c, a, c, d]) this.data.push(...p, ...colour, kind);
  }
  box(x, y, z, l, w, h, colour, kind = 0) {
    const a = [x, y, z], b = [x + l, y, z], c = [x + l, y + w, z], d = [x, y + w, z];
    const e = [x, y, z + h], f = [x + l, y, z + h], g = [x + l, y + w, z + h], k = [x, y + w, z + h];
    const face = (p, q, r, s, m) => this.quad(p, q, r, s, colour.map((v) => v * m), kind);
    if (kind !== 2) face(e, f, g, k, 1);
    face(a, b, f, e, .77);
    face(b, c, g, f, .69);
    face(c, d, k, g, .92);
    face(d, a, e, k, .85);
  }
}

function ladder(mesh, x) {
  // The two bent rails have a chrome finish, with foot plates on the coping.
  const path = [[.32, .34], [.32, H + .36]];
  for (let i = 1; i <= 12; i++) {
    const t = i * PI / 12;
    path.push([.075 + .245 * cos(t), H + .36 + .245 * sin(t)]);
  }
  path.push([-.17, H + .02 - DROP / 2]);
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
  tube(path, .037);
  tube([[-.17, H - .011], [-.17, H + .038 - DROP / 2]], .087);
  mesh.box(x - .05, .27, .31, .1, .10, .075, [.13, .21, .27]);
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
      const left = i === 0 ? -1 : i * .5, right = i === n - 1 ? length + 1 : (i + 1) * .5;
      const stone = .97 + .03 * rand();
      const top = H;
      const face = (d, z, e, w, c, gap = .006) => {
        const p = (t, y, h) => {
          const a = point(t, y, h - DROP * y / R), f = t === left ? gap : -gap;
          a[0] += [f, 0, -f, 0][side];
          a[1] += [0, f, 0, -f][side];
          return a;
        };
        mesh.quad(p(left, d, z), p(right, d, z), p(right, e, w), p(left, e, w), c.map((v) => v * stone));
      };
      face(0, H - .01, R, H - .01, [.68, .69, .65], 0);
      face(R - .001, H - .01, R - .001, H - .13, [.57, .59, .59], 0);
      face(.017, top, R - .022, top, [1.03, 1.015, .965]);
      face(0, H - .02, .017, top, [.9, .92, .87]);
      face(0, H - .125, 0, H - .02, [.74, .79, .79]);
      face(R - .022, top, R, H - .02, [1, .99, .92]);
      face(R, H - .02, R, H - .12, side === 1 ? [.77, .77, .73] : [.96, .94, .875]);
      face(R, H - .12, R - .016, H - .133, [.7, .69, .65]);
    }
  }
}

export function pool() {
  const m = new Mesh();
  m.quad([-100, -100, 0], [100, -100, 0], [100, 100, 0], [-100, 100, 0], [0, 0, 0], 1);
  m.box(-B, -B, .015, L + 2 * B, W + 2 * B, H - .14, [1, 1, 1], 2);

  m.box(-B + .05, -B + .05, 0, L + 2 * B - .10, W + 2 * B - .10, .065, [.28, .35, .38]);
  m.quad([0, 0, .07], [L, 0, .07], [L, W, .07], [0, W, .07], [1, 1, 1], 3);
  for (const [a, b] of [[[0, 0], [L, 0]], [[L, 0], [L, W]], [[L, W], [0, W]], [[0, W], [0, 0]]]) {
    m.quad([...a, .07], [...b, .07], [...b, H - .1], [...a, H - .1], [1, 1, 1], 3);
  }
  coping(m);
  for (const x of [1.68, 2.40]) ladder(m, x);
  for (let i = 0; i < 4; i++) {
    const z = H - .18 - i * .26;
    m.box(1.67, .25, z, .74, .14, .05, [.78, .85, .87]);
    for (let j = 0; j < 3; j++) m.box(1.71, .27 + j * .045, z + .05, .66, .013, .004, [.30, .42, .47]);
  }
  // Ceramic depth numerals on the same slope as the deck.
  const glyph = {
    '0': ['111','101','101','101','111'],
    '1': ['010','110','010','010','111'],
    '2': ['111','001','111','100','111'],
    '3': ['111','001','111','001','111'],
    '4': ['101','101','111','001','001'],
    '5': ['111','100','111','001','111'],
    '6': ['111','100','111','101','111'],
    '7': ['111','001','001','010','010'],
    '8': ['111','101','111','101','111'],
    '9': ['111','101','111','001','111'],
    '.': ['0','0','0','0','1'],
    M: ['00000','10101','11111','10101','10101'],
  };
  const label = REST.toFixed(2) + 'M';
  for (let i = 0; i < 5; i++) {
    const row = Array.from(label, ch => glyph[ch][i]).join('0');
    for (let j = 0; j < row.length; j++) {
      if (row[j] === '1') {
        const d = .095 + i * .028;
        m.box(8.49 + j * .028, W + d, H - DROP * d / R, .028, .028, .002, [.06, .2, .32]);
      }
    }
  }
  // Recessed filter grille on the end wall.
  m.box(L + B, 3.10, .36, .014, .62, .32, [.85, .9, .87]);
  m.box(L + B + .014, 3.15, .402, .012, .52, .239, [.23, .36, .4]);
  for (let i = 0; i < 5; i++) m.box(L + B + .03, 3.15, .42 + .044 * i, .012, .52, .014, [.84, .9, .88]);
  return m;
}

export function buoy() {
  const m = new Mesh();
  const point = (i, j, r = .098) => {
    const a = i * PI / 16, b = j * PI / 4;
    return [(.355 + r * cos(b)) * cos(a), (.355 + r * cos(b)) * sin(a), r * sin(b)];
  };
  for (let i = 0; i < 32; i++) {
    for (let j = 0; j < 8; j++) {
      const light = .76 + .21 * sin((j + .5) * PI / 4) +
        .1 * cos((i + .5) * PI / 16 + 2) * cos((j + .5) * PI / 4);
      const col = (i % 8 < 3 ? [1.14, 1.1, 1.02] : [1.1, .17, .115]).map((x) => x * light);
      m.quad(point(i, j), point(i + 1, j), point(i + 1, j + 1), point(i, j + 1), col);
    }
  }
  return m;
}
