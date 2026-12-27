// Halfway screen for two illuminated semicircles. Lengths are in bend radii.
// At gap zero the two fields are A(x) and A(-x). Evaluate the finite
// aperture integral by Simpson's rule before translating either bend.
const epsilon = 0.02;
const steps = 4096, du = Math.PI / steps;
const scale = du / (3 * Math.sqrt(2 * Math.PI * epsilon));

function field(x) {
  let re = 0, im = 0;
  for (let i = 0; i <= steps; i++) {
    const u = i * du;
    const phase = (u * u / 2 + Math.cos(u) - 1 + x * u) / epsilon;
    const weight = i === 0 || i === steps ? 1 : i % 2 ? 4 : 2;
    re += weight * Math.cos(phase);
    im += weight * Math.sin(phase);
  }
  return { re: scale * re, im: scale * im };
}

function intensity({ re, im }) {
  return re * re + im * im;
}

function detect(gap, x, a, b) {
  // The full gap moves the two apertures by opposite half-gaps.
  const phase = x * gap / (2 * epsilon);
  const c = Math.cos(phase), s = Math.sin(phase);
  const coherent = intensity({
    re: c * (a.re + b.re) + s * (b.im - a.im),
    im: c * (a.im + b.im) + s * (a.re - b.re),
  });
  const left = intensity(a), right = intensity(b);
  return { gap, x, left, right, incoherent: left + right, coherent };
}

const edge = 200;
let fields;

function length(value) {
  if (!Number.isFinite(value) || value < 0 || value > 8) {
    throw new RangeError('Choose a full gap from 0 to 8 bend radii');
  }
  return value;
}

function position(value) {
  if (!Number.isFinite(value) || Math.abs(value) > edge / 1000) {
    throw new RangeError('Choose a detector coordinate from -0.2 to 0.2');
  }
  return value;
}

export function makeBends({ gap = 2.4, x = 0.02, ...unknown } = {}) {
  if (Object.keys(unknown).length) {
    throw new TypeError('Unknown bends option ' + Object.keys(unknown)[0]);
  }
  length(gap);
  position(x);
  function read() {
    return detect(gap, x, field(x), field(-x));
  }
  function scan() {
    fields ??= Array.from({ length: 2 * edge + 1 }, (_, i) => field((i - edge) / 1000));
    return fields.map((a, i) => detect(gap, (i - edge) / 1000, a, fields[2 * edge - i]));
  }
  return {
    read,
    scan,
    gap(value) {
      gap = length(value);
      return read();
    },
    at(value) {
      x = position(value);
      return read();
    },
  };
}
