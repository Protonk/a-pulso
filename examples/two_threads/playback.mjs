// Run with Node 22.7+ from any directory. Exercise the browser's actual curve.
import assert from "node:assert/strict";
import {readFile} from "node:fs/promises";
import {drift, lift} from "../../site/motion.js";
import {angles, axes, decodeFilm, excess, marks} from "../../site/threads.js";

// Known positions from the two formulas shared with Lean.
assert.ok(Math.abs(lift(.25) + .4) < 1e-14);
assert.ok(Math.abs(drift(.5 + Math.LN2) - 2) < 1e-14);
const h = 2**-45;
assert.ok(Math.abs(drift(.5+h) / h - 4) < 1e-12);

// Coincidence of the two projections alone cannot tell above from below.
const top = axes(...angles.above), side = axes(...angles.side);
assert.equal(top.vz, 0);
assert.ok(top.ux*top.vy - top.uy*top.vx > 0);
assert.ok(side.ux === 0 && side.vx === 0 && side.vy === 0 && side.vz === 1);

const bytes = await readFile(new URL("../../site/data/blue.f32", import.meta.url));
const samples = decodeFilm(Uint8Array.from(bytes).buffer);
function heights(t) {
  const z = new Float64Array(961);
  excess(samples, t, z);
  return z;
}

// Five values on one side determine the derivative up to degree four.
// Test each incident interval independently, including both time scales at 1.
let worst = 0;
for (let k=0; k<=110; k++) {
  const t = k<=30 ? .5+k/60 : 1+(k-30)/20;
  const z = heights(t);
  for (const side of [-1,1]) {
    if (k+side < 0 || k+side > 110) continue;
    const h = side/(4*(k+side/2 < 30 ? 60 : 20));
    const a = heights(t+h), b = heights(t+2*h), c = heights(t+3*h), d = heights(t+4*h);
    for (let i=0; i<=480; i++) {
      const j = 2*k*481+i;
      assert.ok(Math.abs(z[i]-samples[j]) < 1e-12);
      assert.ok(b[i] === -b[960-i]);
      const speed = (-25*z[i]+48*a[i]-36*b[i]+16*c[i]-3*d[i])/(12*h);
      worst = Math.max(worst, Math.abs(speed-samples[j+481]));
    }
  }
}
assert.ok(worst < 1e-10, "one-sided speed error "+worst);
for (const run of ["original","push","cut"]) {
  assert.deepEqual(marks(samples,.5,run), {blue:-1.6, gold:-1.6});
}
for (const t of [1,1.1,2,5]) {
  assert.deepEqual(marks(samples,t,"cut"), {blue:-1.6, gold:-1.6});
  assert.equal(marks(samples,t,"push").gold,0);
}
// Check the initial direction relative to gold, below display precision.
for (const u of [.01,.1,.25,.5,.9]) assert.ok(heights(.5+u/60)[240]<0);
// An unmarked label (-5π/24) turns during the numerical coast.
assert.ok(heights(1)[140] > heights(2.5)[140] && heights(5)[140] > heights(2.5)[140]);
const light = marks(samples,1,"push").blue;
assert.ok(Math.abs(light-.292716899)<1e-6);
console.log("Checked 111 knots. Maximum one-sided speed discrepancy", worst);
