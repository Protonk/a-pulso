// Top down, in metres from the far left corner. The only moving inputs
// are the selected frame's fields, marks and recorded additions.
import { L, REST, W } from '../freeboard/dimensions.js';
import { DX, NX, NY } from '../freeboard/fluid.js';

export const DYE_LIMIT = 0.020; // mg/L in the selected half of a cell
const N = NX * NY, litres = DX * DX * 500;
const { abs, max, min, sqrt } = Math;
const clamp = (v) => min(1, max(0, v));

// Quarter-metre seams on the floor shift under the surface. Rim ticks
// mark decimetres in the fixed reference frame, right up to the corners.
function grid(ctx, x, y, vertical) {
  const stride = vertical ? 1 : NX, along = vertical ? NX : 1;
  const span = vertical ? L : W;
  for (let at = 0.25; at < span; at += 0.25) {
    const cell = at / DX - 0.5, i = Math.floor(cell), f = cell - i;
    ctx.moveTo(vertical ? at : 0, vertical ? 0 : at);
    for (let j = 0; j < (vertical ? NY : NX); j++) {
      const a = i * stride + j * along, b = a + stride;
      const u = x[a] * (1 - f) + x[b] * f, v = y[a] * (1 - f) + y[b] * f;
      const z = (j + 0.5) * DX;
      ctx.lineTo((vertical ? at : z) - u, (vertical ? z : at) - v);
    }
    ctx.lineTo(vertical ? at : L, vertical ? W : at);
  }
}

function line(ctx, x, y, u, v) {
  ctx.moveTo(x, y);
  ctx.lineTo(u, v);
}

function ruler(ctx, scale) {
  ctx.lineWidth = max(0.009, 0.9 / scale);
  ctx.strokeStyle = 'rgba(210,253,236,0.54)';
  ctx.beginPath();
  for (let i = 1; i < L * 10; i++) {
    const pos = i / 10, length = i % 10 === 0 ? 0.1 : i % 5 === 0 ? 0.06 : 0.03;
    line(ctx, pos, 0, pos, length);
    line(ctx, pos, W, pos, W - length);
    if (pos < W) {
      line(ctx, 0, pos, length, pos);
      line(ctx, L, pos, L - length, pos);
    }
  }
  ctx.stroke();
}

function texture() {
  const canvas = document.createElement('canvas');
  canvas.width = NX;
  canvas.height = NY;
  const paint = canvas.getContext('2d');
  const pixels = paint.createImageData(NX, NY);
  return {
    pixels,
    draw(ctx, smooth) {
      paint.putImageData(pixels, 0, 0);
      ctx.imageSmoothingEnabled = smooth;
      ctx.drawImage(canvas, 0, 0, L, W);
    },
  };
}

// Contours every 25 mm above and below rest. Interpolate between cell
// centres. At a saddle take the diagonal from top left to bottom right.
function contours(ctx, h) {
  let first;
  function point(x, y) {
    if (first) {
      ctx.moveTo(x, y);
    } else {
      ctx.lineTo(x, y);
    }
    first = !first;
  }
  ctx.beginPath();
  for (let j = 0; j < NY - 1; j++) {
    for (let i = 0; i < NX - 1; i++) {
      const k = j * NX + i, a = h[k], b = h[k + 1], c = h[k + NX], d = h[k + NX + 1];
      const low = Math.floor((min(a, b, c, d) - REST) * 40);
      const high = Math.floor((max(a, b, c, d) - REST) * 40);
      for (let level = low + 1; level <= high; level++) {
        if (level === 0) {
          continue;
        }
        const q = REST + level / 40, x = (i + 0.5) * DX, y = (j + 0.5) * DX;
        first = true;
        if ((a < q) !== (b < q)) {
          point(x + DX * (q - a) / (b - a), y);
        }
        if ((b < q) !== (d < q)) {
          point(x + DX, y + DX * (q - b) / (d - b));
        }
        if ((c < q) !== (d < q)) {
          point(x + DX * (q - c) / (d - c), y + DX);
        }
        if ((a < q) !== (c < q)) {
          point(x, y + DX * (q - a) / (c - a));
        }
      }
    }
  }
  ctx.strokeStyle = 'rgba(210,255,240,0.32)';
  ctx.lineWidth = 0.008;
  ctx.stroke();
}

// Light the surface from the upper left. Steep faces break the reflection
// of a long skylight. The grid underneath shifts with the local normal.
function basin() {
  const surface = texture();
  const x = new Float32Array(N), y = new Float32Array(N);
  return (ctx, h) => {
    const rgb = surface.pixels.data;
    for (let j = 0; j < NY; j++) {
      for (let i = 0; i < NX; i++) {
        const k = i + NX * j, z = h[k] - REST;
        const a = h[i ? k - 1 : k], b = h[i < NX - 1 ? k + 1 : k];
        const c = h[j ? k - NX : k], d = h[j < NY - 1 ? k + NX : k];
        const u = (b - a) / (2 * DX), v = (d - c) / (2 * DX);
        const flat = 1 / sqrt(1 + u * u + v * v);
        const tilt = (0.62 * u + 0.78 * v) * flat;
        const bend = 0.37 / sqrt(1 + 11 * (u * u + v * v));
        x[k] = u * bend;
        y[k] = v * bend;
        const edge = min(i, j, NX - i - 1, NY - j - 1);
        const shade = 1 - 0.37 / (1 + edge * 0.62);
        const sky = (i + 0.52 * j) / NX + 1.8 * tilt;
        const reflection = 1 / (1 + 540 * (sky - 0.32) ** 2) + 0.42 / (1 + 2100 * (sky - 0.23) ** 2);
        const crest = clamp(2.7 * z);
        const light = tilt / (0.033 + abs(tilt));
        const bendLight = clamp(38 * (4 * h[k] - a - b - c - d));
        const glint = (0.45 + 0.55 * crest) / (1 + 4800 * (tilt - 0.068) ** 2);
        const shine = reflection * 0.15 + glint * 0.64 + bendLight * 0.26;
        const glow = clamp(0.18 + 0.29 * j / NY + 0.37 * light + 1.7 * z);
        rgb[4 * k] = (5 + 13 * glow + 168 * shine + 17 * crest) * shade;
        rgb[4 * k + 1] = (42 + 111 * glow + 107 * shine + 32 * crest) * shade;
        rgb[4 * k + 2] = (56 + 110 * glow + 97 * shine + 12 * crest) * shade;
        rgb[4 * k + 3] = 255;
      }
    }
    surface.draw(ctx, true);
    contours(ctx, h);
    ctx.beginPath();
    grid(ctx, x, y, true);
    grid(ctx, x, y, false);
    ctx.strokeStyle = 'rgba(184,244,226,0.19)';
    ctx.lineWidth = 0.007;
    ctx.stroke();
  };
}

// Only a and b were transported. This tapered join is made afresh.
function strokes(ctx, marks) {
  ctx.fillStyle = '#fffdea';
  for (const { a, b, width, age, life, light, persistent } of marks) {
    const dx = b.x - a.x, dy = b.y - a.y;
    const length = sqrt(dx * dx + dy * dy);
    if (length < 0.001) {
      continue;
    }
    const fade = persistent ? 1 : min(1, age * 18) * (1 - age / life);
    const x = a.x + dx / 2, y = a.y + dy / 2;
    const scale = 0.52 * width / length;
    ctx.globalAlpha = clamp(1.5 * light * fade);
    ctx.beginPath();
    line(ctx, a.x, a.y, x + dy * scale, y - dx * scale);
    ctx.lineTo(b.x, b.y);
    ctx.lineTo(x - dy * scale, y + dx * scale);
    ctx.fill();
  }
  ctx.globalAlpha = 1;
}

// A repeated addition still belongs to the same cell. Intensity shows
// its share of the strongest local impulse in this push.
function illuminate(ctx, push, selected) {
  const strength = new Map();
  let peak = 0;
  for (const [k, mx, my, sx, sy] of push.cells) {
    if (mx === 0 && my === 0 && sx === 0 && sy === 0) {
      continue;
    }
    const size = (strength.get(k) ?? 0) + Math.hypot(mx, my);
    strength.set(k, size);
    peak = max(peak, size);
  }
  const hoop = push.contact === 'hoop';
  ctx.fillStyle = hoop ? '#78ffc6' : '#ffb132';
  ctx.beginPath();
  for (const [k, size] of strength) {
    const i = k % NX, x = i * DX, y = Math.floor(k / NX) * DX;
    const u = x + DX, v = y + DX;
    ctx.globalAlpha = (selected ? 1 : 0.78) * (0.23 + 0.77 * size / (peak || 1));
    ctx.fillRect(x + 0.002, y + 0.002, DX - 0.004, DX - 0.004);
    if (selected) {
      if (!i || !strength.has(k - 1)) {
        line(ctx, x, y, x, v);
      }
      if (i === NX - 1 || !strength.has(k + 1)) {
        line(ctx, u, y, u, v);
      }
      if (!strength.has(k - NX)) {
        line(ctx, x, y, u, y);
      }
      if (!strength.has(k + NX)) {
        line(ctx, x, v, u, v);
      }
    }
  }
  ctx.globalAlpha = 1;
  if (selected) {
    ctx.strokeStyle = hoop ? '#cbffe1' : '#ffdc8f';
    ctx.lineWidth = 0.017;
    ctx.stroke();
  }
}

// Use a separate, unfiltered texel for each measured concentration.
function concentration(ctx, layer, h, dye, ink) {
  const start = layer === 'upper' ? 0 : N, rgb = ink.pixels.data;
  ctx.beginPath();
  for (let k = 0; k < N; k++) {
    const value = dye[start + k] / (h[k] * litres), f = clamp(value / DYE_LIMIT);
    rgb[4 * k] = 255;
    rgb[4 * k + 1] = 44 + 158 * f;
    rgb[4 * k + 2] = 127 + 59 * f;
    rgb[4 * k + 3] = 255 * clamp(12 * f);
    if (value > DYE_LIMIT) {
      const x = (k % NX + 0.5) * DX, y = (Math.floor(k / NX) + 0.5) * DX;
      ctx.moveTo(x + DX * 0.2, y);
      ctx.arc(x, y, DX * 0.2, 0, 2 * Math.PI);
    }
  }
  ink.draw(ctx, false);
  ctx.fillStyle = '#4a1435';
  ctx.fill();
}

function target(ctx, { x, y, radius }) {
  ctx.beginPath();
  ctx.arc(x, y, radius, 0, 2 * Math.PI);
  for (const sign of [-1, 1]) {
    line(ctx, x + sign * radius, y, x + sign * (radius + 0.11), y);
    line(ctx, x, y + sign * radius, x, y + sign * (radius + 0.11));
  }
  ctx.lineWidth = 0.042;
  ctx.strokeStyle = '#401530';
  ctx.stroke();
  ctx.lineWidth = 0.019;
  ctx.strokeStyle = '#fff9e5';
  ctx.stroke();
}

export function picture(canvas) {
  const ctx = canvas.getContext('2d', { alpha: false });
  const water = basin(), ink = texture();
  return ({ h, marks = [], pushes = [], selected, dye, layer = 'off', aim }) => {
    const height = max(1, Math.round(canvas.clientWidth * min(devicePixelRatio, 2) / 2));
    if (canvas.height !== height || canvas.width !== 2 * height) {
      canvas.width = 2 * height;
      canvas.height = height;
    }
    const scale = height / W;
    ctx.setTransform(scale, 0, 0, scale, 0, 0);
    water(ctx, h);
    strokes(ctx, marks);
    for (const push of pushes) {
      if (selected?.contact !== push.contact || selected.tick !== push.tick) {
        illuminate(ctx, push, false);
      }
    }
    if (selected) {
      illuminate(ctx, selected, true);
    }
    if (dye && layer !== 'off') {
      concentration(ctx, layer, h, dye, ink);
    }
    ruler(ctx, scale);
    if (aim && aim.radius > 0) {
      target(ctx, aim);
    }
  };
}
