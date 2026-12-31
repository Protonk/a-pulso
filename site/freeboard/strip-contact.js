import { REST, W } from './dimensions.js';
import {
  contactLoss,
  kickWork,
  modeImpulse,
  modeResponse,
  modeSlip,
  rotorSpeed,
  velocityChange,
} from './reading.js';

// x' = sin(k x) U(t), k = π / width. Supply the signed integral of U in
// metres from the point's birth. A displayed point can round to a wall,
// so keep the birth coordinate when reading the path again.
export function sinePath(x, integral, width = W) {
  if (
    !Number.isFinite(x) || !Number.isFinite(integral) || !Number.isFinite(width) ||
    width <= 0 || x < 0 || x > width
  ) {
    throw new RangeError('Use a finite integral and a point inside a positive-width strip');
  }
  if (x === 0 || x === width || integral === 0) {
    return x;
  }
  // log tan(k x/2) increases by k times the integral. Reflect about the
  // middle so that the tangent is never evaluated near its pole.
  const halfPi = Math.PI / 2, distance = Math.min(x, width - x);
  const fraction = distance / width;
  const start = fraction < Number.EPSILON
    ? Math.log(distance) - Math.log(width) + Math.log(halfPi)
    : Math.log(Math.tan(halfPi * fraction));
  const end = (x > width / 2 ? -start : start) + Math.PI * (integral / width);
  // Use the smaller of the tangent and cotangent. For subnormal distances
  // apply the width scale before converting back from the logarithm.
  const ratio = Math.exp(-Math.abs(end));
  const offset = ratio < Number.EPSILON
    ? Math.exp(Math.log(width) - Math.log(halfPi) - Math.abs(end))
    : width * (Math.atan(ratio) / halfPi);
  return end > 0 ? width - offset : offset;
}

// At one dated impulse change only U₁, in m/s. The corresponding term of
// the strip energy is H U₁²/4. Work is signed, including braking.
export function modeKick(velocity, change, depth = REST) {
  if (![velocity, change, depth].every(Number.isFinite) || depth <= 0) {
    throw new RangeError('Use finite modal velocities and positive depth');
  }
  const work = kickWork(depth, velocity, change);
  const next = velocity + change;
  if (!Number.isFinite(next) || !Number.isFinite(work)) {
    throw new RangeError('Unresolved modal impulse');
  }
  return { velocity: next, work };
}

// One free rotor contact with a prescribed signed lever B. Its angular
// momentum pairing is I Ω + B H U₁/2. This control has no moving patches.
export function modeRotorContact({ velocity, omega, inertia, lever, strength, depth = REST }) {
  if (
    ![velocity, omega, inertia, lever, strength, depth].every(Number.isFinite) ||
    inertia <= 0 || depth <= 0 || strength < 0 || strength > 1
  ) {
    throw new RangeError('Use positive depth and inertia, finite speeds and lever, and strength in [0,1]');
  }
  const slip = modeSlip(lever, omega, velocity);
  const response = modeResponse(inertia, lever, 2 / depth);
  const impulse = modeImpulse(strength, slip, response);
  const water = modeKick(velocity, velocityChange(depth, impulse), depth);
  const next = rotorSpeed(inertia, lever, omega, impulse);
  const loss = contactLoss(impulse, slip, strength);
  if (![response, next, loss].every(Number.isFinite)) {
    throw new RangeError('Unresolved rotor contact');
  }
  return { velocity: water.velocity, omega: next, impulse, waterWork: water.work, loss };
}
