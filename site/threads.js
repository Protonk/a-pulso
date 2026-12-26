// A pulso, Figure 1. Coordinates are lifted through one period. Blue's extra
// height and vertical speed share a table. See examples/two_threads/build.py for its source.
const {abs, cos, sin, PI, min, max, floor, ceil, exp, expm1, hypot} = Math;
const intervals = 960, half = 480, cols = half + 1;
const y = Float64Array.from({length: intervals + 1}, (_, i) => (i-half)*PI/half);
const c = y.map(u => -sin(u)); // r = y + π/2
c[0] = c[half] = c[intervals] = 0;
const rise = t => t <= 0 || t >= 1 ? 0 : -1.6 * sin(PI*t)**4;
const drift = t => -4 * expm1(.5-t);

export const angles = {angle:[.27,-.56], side:[0,0], above:[PI/4,-PI/2]};

// Screen right and screen up. Their cross product points toward the
// observer, so the xy determinant must be positive when seen from above.
export function axes(azimuth, tilt) {
  const ux = sin(azimuth), uy = cos(azimuth);
  const vx = uy*sin(tilt), vy = -ux*sin(tilt);
  const vz = abs(tilt) === PI/2 ? 0 : cos(tilt);
  return {ux,uy,vx,vy,vz};
}

export async function loadFilm() {
  const response = await fetch(new URL("data/blue.f32", import.meta.url));
  if (!response.ok) throw Error(response.statusText);
  return decodeFilm(await response.arrayBuffer());
}

// 30 driven intervals and 80 coast intervals share the knot at switch-off.
// Each knot supplies two rows, excess height and its model-time derivative.
const stop = 30, last = stop + 80;
export function decodeFilm(buffer) {
  const bytes = new DataView(buffer);
  if (bytes.byteLength !== (last+1)*2*cols*4) throw Error("Incomplete exposure");
  const samples = Float32Array.from({length: bytes.byteLength/4}, (_, i) => bytes.getFloat32(i*4, true));
  const light = 2*stop*cols + 240;
  if (abs(samples[light] - .292716899) > 1e-6 || abs(samples[light+cols] - 1.932509941) > 1e-6)
    throw Error("Unexpected height or speed at switch-off");
  return samples;
}

// Hermite interpolation. Both sides of every knot use the same
// physical velocity, even where the time step changes. Reflect about π/2.
export function excess(samples, t, out, stride=1) {
  const rate = t < 1 ? 60 : 20;
  const x = t < 1 ? max(0, rate*(t-.5)) : min(last, stop+rate*(t-1));
  const k = min(last-1, floor(x)), u = x-k;
  const a = (1+2*u)*(1-u)**2, b = u*(1-u)**2/rate;
  // Initially the excess height, speed and acceleration all vanish.
  // A cubic with just the first two zeros can start in the wrong direction.
  const d = k===0 ? (4-3*u)*u**3 : (3-2*u)*u**2;
  const e = (u-1)*(k===0 ? u**3 : u**2)/rate;
  for (let i = 0; i <= half; i += stride) {
    const j = 2*k*cols + i;
    const h = a*samples[j] + b*samples[j+cols] + d*samples[j+2*cols] + e*samples[j+3*cols];
    out[i] = h;
    out[intervals-i] = -h;
  }
}

// This function also supplies the data for the accessible marked-particle reading.
export function marks(samples, t, run) {
  const z = new Float64Array(intervals+1);
  if (run === "push") excess(samples, t, z, 1);
  const gold = rise(run === "cut" ? .5 : t);
  return {gold, blue: gold + z[240]};
}

const colors = ["#42b5ff", "#ffad36"];
const cores = ["#def6ff", "#fff3c4"];
const density = Float32Array.from({length: 4097}, (_, i) => 1-exp(-i/340));
const tone = x => density[min(4096, floor(x))];

export function makePlate(canvas, samples) {
  const ctx = canvas.getContext("2d");
  const xs = new Float64Array(intervals+1), zs = xs.slice(), extra = xs.slice();
  let image, w, h, ink, dpr, scale;
  let ux, uy, vx, vy, vz;

  // Orthographic. Side looks along x. Above discards z exactly. The screen
  // separation on the first pass is for comparing two identical photographs.
  function project(t, run, blue, separation, stride) {
    const a = rise(run === "cut" ? .5 : t);
    const shift = run === "original" ? 0 : drift(t);
    const changed = blue && run === "push";
    if (changed) excess(samples, t, extra, stride);
    const offset = (blue ? 1 : -1)*separation;
    for (let i=0; i<=intervals; i+=stride) {
      const x = y[i] + shift*c[i], z = a*c[i] + (changed ? extra[i] : 0);
      xs[i] = w*.5 + scale*(ux*x + uy*y[i]);
      zs[i] = h*.5 - scale*(vx*x + vy*y[i] + vz*z + offset);
    }
  }

  function frame(azimuth, tilt, run, gap, zoom) {
    const box = canvas.getBoundingClientRect();
    dpr = min(2, 1800/box.width, 1320/box.height, max(1.5, devicePixelRatio));
    const width = max(1, Math.round(box.width*dpr)), height = max(1, Math.round(box.height*dpr));
    if (!image || w !== width || h !== height) {
      w = canvas.width = width;
      h = canvas.height = height;
      image = ctx.createImageData(w, h);
      ink = [new Float32Array(w*h), new Float32Array(w*h)];
    } else {
      ink[0].fill(0);
      ink[1].fill(0);
    }
    ({ux,uy,vx,vy,vz} = axes(azimuth, tilt));
    // Fit a whole take, never just the current curve. Use one common
    // framing from the end of rewind through both possible replays.
    scale = 1;
    function fit(take, dates, offset) {
      let dx = .1, dz = .1;
      for (const t of dates) {
        for (const blue of [true, false]) {
          project(t, take, blue, offset, 12);
          for (let i=0; i<=intervals; i+=12) {
            dx = max(dx, abs(xs[i]-w*.5));
            dz = max(dz, abs(zs[i]-h*.5));
          }
        }
      }
      return min(.46*w/dx, .45*h/dz, .21*w, .28*h);
    }
    const replay = min(fit("push", [.5,.8,1,1.5,2.5,5], 0),fit("cut", [.5,5], 0));
    const separate = run === "original" ? fit(run,[0,.5],gap) : replay;
    scale = zoom*(replay + min(gap/.78,1)*(separate-replay));
  }

  // Accumulate a photographic exposure in two separate channels. Integrating
  // in model time makes pausing, scrubbing and slow devices give the same ink.
  function trace(channel, weight, stride) {
    let x = xs[0], z = zs[0];
    for (let i=stride; i<=intervals; i+=stride) {
      const dx = xs[i]-x, dz = zs[i]-z;
      const n = max(1, ceil(max(abs(dx),abs(dz))));
      const amount = weight*hypot(dx,dz)/n;
      for (let j=0; j<n; j++) {
        const u=x+dx*j/n, v=z+dz*j/n;
        if (u<0 || v<0 || u>=w-1 || v>=h-1) continue;
        const ix=floor(u), iy=floor(v), f=u-ix, g=v-iy, k=iy*w+ix;
        channel[k] += amount*(1-f)*(1-g);
        channel[k+1] += amount*f*(1-g);
        channel[k+w] += amount*(1-f)*g;
        channel[k+w+1] += amount*f*g;
      }
      x = xs[i]; z = zs[i];
    }
  }

  function develop() {
    const rgba=image.data, b=ink[0], g=ink[1];
    for (let i=0,j=0; i<b.length; i++,j+=4) {
      if (b[i]+g[i] < .01) { rgba[j+3]=0; continue; }
      const x=b[i], y=g[i];
      rgba[j]   = 255*tone(.11*x+1.17*y);
      rgba[j+1] = 255*tone(.53*x+.46*y);
      rgba[j+2] = 255*tone(1.24*x+.072*y);
      rgba[j+3] = 255;
    }
    ctx.putImageData(image, 0, 0);
    ctx.globalCompositeOperation = "lighter";
  }

  function line(col, size, alpha, blur=0) {
    ctx.beginPath();
    for (let i=0; i<=intervals; i++) ctx.lineTo(xs[i],zs[i]);
    ctx.globalAlpha = alpha;
    ctx.lineWidth = size*dpr;
    ctx.shadowBlur = blur*dpr;
    ctx.shadowColor = ctx.strokeStyle = col;
    ctx.stroke();
    ctx.shadowBlur = 0;
    ctx.globalAlpha = 1;
  }

  function beads(color) {
    for (const i of [240,720]) {
      const x=xs[i], z=zs[i], radius=15*dpr;
      const glow=ctx.createRadialGradient(x,z,0,x,z,radius);
      glow.addColorStop(0,color);
      glow.addColorStop(.23,color+"60");
      glow.addColorStop(1,color+"00");
      ctx.fillStyle=glow;
      ctx.fillRect(x-radius,z-radius,2*radius,2*radius);
      ctx.fillStyle="#fff";
      ctx.beginPath();
      ctx.arc(x,z,2.45*dpr,0,2*PI);
      ctx.fill();
    }
  }

  return ({t, run, separation, azimuth, tilt, zoom, exposure}) => {
    frame(azimuth, tilt, run, separation, zoom);
    const original = run === "original";
    const coasting = run === "push" && t>=1;
    const start = original ? 0 : (coasting ? 1 : .5);
    const span = (t-start)*exposure;
    const count = span>0 ? min(360,ceil(span*(coasting ? 270 : 680))) : 0;
    const fade = coasting || run === "cut" ? 1 : min(1,(1-t)*7,original ? separation/.78 : 1);
    const stride = 4;
    if (count && fade>0) {
      for (let j=0; j<count; j++) {
        const u = j/count;
        const time = t-span*(1-u);
        const weight = (j%6===0 ? 2.1 : .8)*fade*(.3+.7*u)*dpr*150*min(1,span*4)*320/count;
        for (let a=0;a<2;a++) {
          project(time,run,a===0,separation,stride);
          trace(ink[a],weight,stride);
        }
      }
    }
    develop();
    ctx.lineJoin = "round";
    ctx.lineCap = "round";
    for (let a=0; a<2; a++) {
      if (coasting && span>0) {
        // Outline where this exposure opened, even with a short shutter.
        project(t-span,run,a===0,0,1);
        line(colors[a],.75,.48*min(1,span*4));
      }
      project(t,run,a===0,separation,1);
      line(colors[a],2.5,.24,8);
      line(colors[a],1.65,.56,3);
      line(cores[a],.86,.93);
      beads(colors[a]);
    }
  };
}
