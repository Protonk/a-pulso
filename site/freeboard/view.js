import { surfaceVelocity } from '../motion.js';
import { HEIGHT, WIDTH } from './traces.js';
import { waterHeight } from './contact.js';
import { DX, NX, NY } from './fluid.js';
import { waterfall } from './sheets.js';
import { COLS, ROWS } from './runoff.js';
import { fragment, vertex } from './shaders.js';
import { buoy, pool, random } from './model.js';
import { CREST, L, REST, W } from './dimensions.js';

function program(gl) {
  const prog = gl.createProgram();
  for (const [type, src] of [[gl.VERTEX_SHADER, vertex], [gl.FRAGMENT_SHADER, fragment]]) {
    const shader = gl.createShader(type);
    gl.shaderSource(shader, src);
    gl.compileShader(shader);
    if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS)) {
      throw new Error(gl.getShaderInfoLog(shader));
    }
    gl.attachShader(prog, shader);
  }
  gl.linkProgram(prog);
  if (!gl.getProgramParameter(prog, gl.LINK_STATUS)) {
    throw new Error(gl.getProgramInfoLog(prog));
  }
  gl.useProgram(prog);
  return prog;
}

// Jitter interior sites and prefer the short diagonal in each cell.
export function surface(nx = 48, ny = 24, pattern = 'short', refine = true, indexed = false) {
  const rand = random(86), points = [], faces = [], grid = [];
  const jitter = pattern === 'short' ? 0.62 : 0;
  for (let j = 0; j <= ny; j++) {
    for (let i = 0; i <= nx; i++) {
      const interior = i > 0 && i < nx && j > 0 && j < ny;
      const x = (i + (interior ? (rand() - 0.5) * jitter : 0)) * L / nx;
      const y = (j + (interior ? (rand() - 0.5) * jitter : 0)) * W / ny;
      const c = points.push({ x, y, z: 0, foam: 0 }) - 1;
      grid.push(c);
      if (i === 0 || j === 0) {
        continue;
      }
      const a = grid[grid.length - nx - 3], b = grid[grid.length - nx - 2], d = grid[grid.length - 2];
      if ((i === 1 || i === nx || j === 1 || j === ny) && NX % nx === 0 && NY % ny === 0) {
        // A fan in each outer cell samples every finite-volume boundary face.
        const mid = points.push({ x: (i - 0.5) * L / nx, y: (j - 0.5) * W / ny, z: 0, foam: 0 }) - 1;
        const fan = (from, to, n) => {
          const u = points[from], v = points[to];
          let prev = from;
          for (let k = 0; k < n; k++) {
            const w = (k + 0.5) / n;
            const next = points.push({ x: u.x + (v.x - u.x) * w, y: u.y + (v.y - u.y) * w, z: 0, foam: 0 }) -
              1;
            faces.push(mid, prev, next);
            prev = next;
          }
          faces.push(mid, prev, to);
        };
        fan(a, b, j === 1 ? NX / nx : 0);
        fan(b, c, i === nx ? NY / ny : 0);
        fan(c, d, j === ny ? NX / nx : 0);
        fan(d, a, i === 1 ? NY / ny : 0);
        continue;
      }
      const length = (u, v) => Math.hypot(points[u].x - points[v].x, points[u].y - points[v].y);
      const split = pattern === 'short'
        ? length(a, c) < length(b, d)
        : pattern === 'alternate' && (i + j) % 2 === 1;
      if (split) {
        faces.push(a, b, c, a, c, d);
      } else {
        faces.push(a, b, d, b, c, d);
      }
    }
  }
  // Neighbours share one midpoint. Relax each new height onto its old
  // edge in quiet water, so the large facets return without a visible
  // change of triangulation. At the walls keep every original face centre.
  const triangles = [];
  if (refine) {
    const edges = new Map();
    const midpoint = (i, j) => {
      const key = Math.min(i, j) * faces.length + Math.max(i, j);
      if (edges.has(key)) {
        return edges.get(key);
      }
      const a = points[i], b = points[j];
      const p = points.push({ x: (a.x + b.x) / 2, y: (a.y + b.y) / 2, z: 0, foam: 0, a, b }) - 1;
      edges.set(key, p);
      return p;
    };
    for (let i = 0; i < faces.length; i += 3) {
      const a = faces[i], b = faces[i + 1], c = faces[i + 2];
      const d = midpoint(a, b), e = midpoint(b, c), f = midpoint(c, a);
      triangles.push(a, d, f, d, b, e, f, e, c, d, e, f);
    }
  }
  // WebGL reserves the largest index of each type for primitive restart.
  const Index = points.length <= 65535 ? Uint16Array : Uint32Array;
  const indices = new Index(refine ? triangles : faces);
  const data = new Float32Array(points.length * 7);
  let expanded, dirty = true;
  function trianglesForContact() {
    if (!expanded) {
      expanded = new Float32Array(indices.length * 7);
    }
    if (dirty) {
      for (let i = 0; i < indices.length; i++) {
        const start = indices[i] * 7;
        for (let j = 0; j < 7; j++) {
          expanded[7 * i + j] = data[start + j];
        }
      }
      dirty = false;
    }
    return expanded;
  }
  function update(_time, sim) {
    let i = 0;
    for (const p of points) {
      const { x, y } = p;
      const depth = sim.height(x, y);
      if (sim.readSurface) {
        // The strip supplies the sum of every retained cosine.
        sim.readSurface(x, y, p);
      } else {
        p.u = surfaceVelocity(sim.sample(sim.mx, x, y) / depth, sim.sample(sim.sx, x, y) / depth);
        p.v = surfaceVelocity(sim.sample(sim.my, x, y) / depth, sim.sample(sim.sy, x, y) / depth);
      }
      // Measure the rise above neighbours on the solver grid. There is no
      // white cap on a high flat surface. Keep the wall vertices exact.
      const span = 2 * DX;
      const bend = depth - 0.25 * (sim.height(x - span, y) + sim.height(x + span, y) +
            sim.height(x, y - span) + sim.height(x, y + span));
      p.foam = Math.min(1, Math.max(0, bend * 275)) * Math.min(1, Math.max(0, (depth - REST) * 78));
      p.z = depth;
      if (p.a) {
        const flat = (p.a.z + p.b.z) / 2;
        const deviation = depth - flat;
        const detail = Math.min(
          1,
          Math.max(
            0,
            (Math.abs(deviation) - 0.0004) * 180 +
              (Math.abs(p.a.z - p.b.z) - 0.006) * 21,
          ),
        );
        p.z = flat + deviation * detail * detail * (3 - 2 * detail);
      }
      data[i++] = x;
      data[i++] = y;
      data[i++] = p.z;
      data[i++] = p.foam;
      data[i++] = p.u;
      data[i++] = p.v;
      data[i++] = 5;
    }
    dirty = true;
    return indexed ? data : trianglesForContact();
  }
  if (indexed) {
    update.indices = indices;
    update.expanded = trianglesForContact;
  }
  return update;
}

export function camera(w, h, mesh) {
  const portrait = w / h < 0.91;
  const a = portrait ? 1.14 : 0.59, e = portrait ? 0.89 : 0.67;
  const c = Math.cos(a);
  const s = Math.sin(a);
  const el = Math.sin(e);
  const up = Math.cos(e);
  const k = Math.min(
    w * (portrait ? 0.90 : 0.79) / (10.68 * c + 5.68 * s),
    h * 0.755 / ((10.68 * s + 5.68 * c) * el + CREST * up),
  );
  function point(x, y, z = REST) {
    const dx = (x - w * 0.5) / k, dy = ((y - h * 0.5) / k + up * (z - 0.67)) / el;
    return [L * 0.5 + c * dx + s * dy, W * 0.5 - s * dx + c * dy];
  }
  function hit(x, y) {
    const [a, b] = point(x, y, 0);
    return waterHeight(mesh(), a, b, s * up / el, c * up / el);
  }
  function project(x, y, z = REST) {
    x -= L * 0.5;
    y -= W * 0.5;
    return [w * 0.5 + k * (c * x - s * y), h * 0.5 + k * (el * (s * x + c * y) - up * (z - 0.67))];
  }

  return { c, s, el, up, k, point, project, hit };
}

export function scene(canvas, options = {}) {
  const gl = canvas.getContext('webgl2', { antialias: options.antialias ?? true, alpha: true });
  if (!gl) {
    throw new Error('Freeboard requires WebGL 2.');
  }
  const prog = program(gl), loc = (name) => gl.getUniformLocation(prog, name);
  const view = loc('view'),
    scale = loc('scale'),
    move = loc('move'),
    clock = loc('clock'),
    ring = loc('ring');
  gl.uniform1f(loc('level'), REST);
  gl.uniform1f(loc('crest'), CREST);
  gl.enable(gl.DEPTH_TEST);
  const dynamic = gl.createBuffer();
  function bind(buffer) {
    gl.bindBuffer(gl.ARRAY_BUFFER, buffer);
    for (let i = 0; i < 3; i++) {
      gl.enableVertexAttribArray(i);
      gl.vertexAttribPointer(i, i === 2 ? 1 : 3, gl.FLOAT, false, 28, i * 12);
    }
  }
  function fixed(mesh) {
    const buffer = gl.createBuffer();
    bind(buffer);
    gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(mesh.data), gl.STATIC_DRAW);
    return () => {
      bind(buffer);
      gl.drawArrays(gl.TRIANGLES, 0, mesh.data.length / 7);
    };
  }
  const drawPool = fixed(pool()), drawBuoy = fixed(buoy());
  const waves = surface(options.nx, options.ny, options.pattern, true, true);
  const water = gl.createBuffer(), elements = gl.createBuffer();
  const indexType = waves.indices instanceof Uint16Array ? gl.UNSIGNED_SHORT : gl.UNSIGNED_INT;
  gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, elements);
  gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, waves.indices, gl.STATIC_DRAW);
  const sheets = waterfall();
  const dye = gl.createTexture();
  gl.activeTexture(gl.TEXTURE2);
  gl.bindTexture(gl.TEXTURE_2D, dye);
  gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR_MIPMAP_LINEAR);
  for (const axis of [gl.TEXTURE_WRAP_S, gl.TEXTURE_WRAP_T]) {
    gl.texParameteri(gl.TEXTURE_2D, axis, gl.CLAMP_TO_EDGE);
  }
  gl.texImage2D(gl.TEXTURE_2D, 0, gl.R8, WIDTH, HEIGHT, 0, gl.RED, gl.UNSIGNED_BYTE, null);
  gl.generateMipmap(gl.TEXTURE_2D);
  gl.uniform1i(loc('dye'), 2);
  const light = loc('traced');
  const wet = new Uint8Array(COLS * ROWS);
  let hasPuddles = false;
  const ground = gl.createTexture();
  gl.activeTexture(gl.TEXTURE1);
  gl.bindTexture(gl.TEXTURE_2D, ground);
  gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR);
  gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.LINEAR);
  for (const axis of [gl.TEXTURE_WRAP_S, gl.TEXTURE_WRAP_T]) {
    gl.texParameteri(gl.TEXTURE_2D, axis, gl.CLAMP_TO_EDGE);
  }
  gl.texImage2D(gl.TEXTURE_2D, 0, gl.R8, COLS, ROWS, 0, gl.RED, gl.UNSIGNED_BYTE, null);
  gl.uniform1i(loc('wet'), 1);
  gl.activeTexture(gl.TEXTURE0);
  // The opaque pass shares the water shader. Give its sampler a separate
  // texture while drawing into the tank. This also supplies a pale tile
  // colour if the offscreen framebuffer is unavailable.
  const tile = gl.createTexture();
  gl.bindTexture(gl.TEXTURE_2D, tile);
  gl.texImage2D(
    gl.TEXTURE_2D,
    0,
    gl.RGBA8,
    1,
    1,
    0,
    gl.RGBA,
    gl.UNSIGNED_BYTE,
    new Uint8Array([178, 220, 226, 255]),
  );
  gl.uniform1i(loc('tank'), 0);
  const frame = gl.createFramebuffer(), depth = gl.createRenderbuffer();
  let color, ready = false;
  function resizeTank(width, height) {
    ready = false;
    gl.bindTexture(gl.TEXTURE_2D, tile);
    if (color) {
      gl.deleteTexture(color);
    }
    color = gl.createTexture();
    if (!frame || !depth || !color) {
      return;
    }
    gl.bindFramebuffer(gl.FRAMEBUFFER, frame);
    gl.bindTexture(gl.TEXTURE_2D, color);
    gl.texStorage2D(gl.TEXTURE_2D, 1, gl.RGBA8, width, height);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR);
    for (const axis of [gl.TEXTURE_WRAP_S, gl.TEXTURE_WRAP_T]) {
      gl.texParameteri(gl.TEXTURE_2D, axis, gl.CLAMP_TO_EDGE);
    }
    gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, color, 0);
    gl.bindRenderbuffer(gl.RENDERBUFFER, depth);
    gl.renderbufferStorage(gl.RENDERBUFFER, gl.DEPTH_COMPONENT24, width, height);
    gl.framebufferRenderbuffer(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.RENDERBUFFER, depth);
    ready = gl.checkFramebufferStatus(gl.FRAMEBUFFER) === gl.FRAMEBUFFER_COMPLETE;
    gl.bindRenderbuffer(gl.RENDERBUFFER, null);
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    gl.bindTexture(gl.TEXTURE_2D, tile);
  }
  let drawn;
  const api = { draw, resize };
  function resize(cap = 2) {
    const w = canvas.clientWidth;
    const h = canvas.clientHeight;
    if (!w || !h) {
      return;
    }
    const dpr = Math.min(devicePixelRatio, cap, Math.sqrt(4600000 / (w * h)));
    canvas.width = Math.round(w * dpr);
    canvas.height = Math.round(h * dpr);
    const { c, s, el, up, k, point, project, hit } = camera(w, h, () => drawn && waves.expanded());
    Object.assign(api, { point, project, hit });
    const width = gl.drawingBufferWidth, height = gl.drawingBufferHeight;
    gl.viewport(0, 0, width, height);
    gl.uniform4f(view, c, -s, el, up);
    gl.uniform2f(scale, 2 * k / w, 2 * k / h);
    gl.uniform2f(loc('pixels'), width, height);
    resizeTank(width, height);
  }
  function opaque({ x: bx, y: by, z: bz, angle }) {
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.uniform4f(move, 0, 0, 0, 0);
    drawPool();
    gl.uniform4f(move, bx, by, bz, angle);
    drawBuoy();
    gl.uniform4f(move, 0, 0, 0, 0);
  }
  function draw(t, sim, traces, extra) {
    const active = !!traces?.marks.length;
    gl.uniform1i(light, active ? 1 : 0);
    if (active) {
      gl.activeTexture(gl.TEXTURE2);
      gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, 0, WIDTH, HEIGHT, gl.RED, gl.UNSIGNED_BYTE, traces.paint());
      gl.generateMipmap(gl.TEXTURE_2D);
      gl.activeTexture(gl.TEXTURE0);
    }
    gl.uniform1f(clock, t);
    const puddles = sim.runoff.ground;
    const { x: bx, y: by, z: bz } = puddles.ring;
    if (puddles.wet || hasPuddles) {
      hasPuddles = puddles.wet;
      for (let i = 0; i < wet.length; i++) {
        wet[i] = Math.min(255, Math.sqrt(puddles.h[i]) * 2400);
      }
      gl.activeTexture(gl.TEXTURE1);
      gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, 0, COLS, ROWS, gl.RED, gl.UNSIGNED_BYTE, wet);
      gl.activeTexture(gl.TEXTURE0);
    }
    gl.uniform3f(ring, bx, by, bz);
    // Render the underwater image directly at one sample per pixel.
    // The visible scene keeps the canvas's antialiased edges.
    if (ready) {
      gl.bindTexture(gl.TEXTURE_2D, tile);
      gl.bindFramebuffer(gl.FRAMEBUFFER, frame);
      opaque(puddles.ring);
      gl.bindFramebuffer(gl.FRAMEBUFFER, null);
      gl.bindTexture(gl.TEXTURE_2D, color);
    }
    opaque(puddles.ring);
    bind(water);
    const data = waves(t, sim);
    drawn = true;
    gl.bufferData(gl.ARRAY_BUFFER, data, gl.DYNAMIC_DRAW);
    gl.drawElements(gl.TRIANGLES, waves.indices.length, indexType, 0);
    if (sim.runoff.count) {
      triangles(sheets(sim));
    }
    if (extra?.length) {
      triangles(extra);
    }
  }
  // A toy can submit ordinary world-space triangles. Keep the GL
  // resources, transforms and depth test owned by the scene.
  function triangles(vertices) {
    bind(dynamic);
    gl.bufferData(gl.ARRAY_BUFFER, vertices, gl.DYNAMIC_DRAW);
    gl.drawArrays(gl.TRIANGLES, 0, vertices.length / 7);
  }
  resize();
  return api;
}
