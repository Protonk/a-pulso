import { landing } from '../motion.js';
import { CREST, DROP, L, RIM, W } from './dimensions.js';
import { G, isEndWall, outward } from './fluid.js';

// The standard coping supplies g * DROP of specific energy, followed by
// free fall from its outer edge. The tick-based outlet uses the same law.
export const ACCEL = G * DROP / RIM, flight = Math.sqrt(2 * (CREST - DROP) / G);
export const exitSpeed = (normal) => Math.sqrt(normal ** 2 + 2 * G * DROP);
export const lipTime = (normal, exit) => 2 * RIM / (normal + exit);

function horizontal(side, along, distance, normal, tangent) {
  const sign = outward(side), out = sign * distance;
  return isEndWall(side)
    ? { x: (side === 1 ? L : 0) + out, y: along, vx: sign * normal, vy: tangent }
    : { x: along, y: (side === 2 ? W : 0) + out, vx: tangent, vy: sign * normal };
}

export function impact(side, along, tangent, exit, lip) {
  const end = landing(along, lip + flight, tangent);
  return horizontal(side, end, RIM + flight * exit, exit, tangent);
}

// A dated parcel is independent of frames, lanes and deposit bins. Time
// is in seconds, along in metres from the low-coordinate end of the wall.
export function release({ time, side, along, volume, normal, tangent }) {
  if (
    !Number.isInteger(side) || side < 0 || side > 3 ||
    ![time, along, volume, normal, tangent].every(Number.isFinite) ||
    time < 0 || along < 0 || along > (isEndWall(side) ? W : L) || volume <= 0 || normal < 0
  ) {
    throw new RangeError('Choose a wall point, nonnegative date and outward speed, and positive volume');
  }
  const exit = exitSpeed(normal), lip = lipTime(normal, exit);
  const airborne = time + lip, arrival = time + (lip + flight);
  if (
    !(time < airborne && airborne < arrival) ||
    ![arrival, landing(along, lip + flight, tangent), volume * exit, volume * tangent].every(Number.isFinite)
  ) {
    throw new RangeError('Unresolved travel time, position or momentum');
  }
  // As in the player, the ramp is continued straight. Mark the first
  // departure from the source face instead of claiming a corner law.
  const length = isEndWall(side) ? W : L;
  const edge = tangent < 0 ? -along / tangent : tangent > 0 ? (length - along) / tangent : Infinity;
  const leavesFace = edge < lip ? time + edge : null;
  return Object.freeze({
    time,
    side,
    along,
    volume,
    normal,
    tangent,
    exit,
    lip,
    airborne,
    arrival,
    leavesFace,
  });
}

// Horizontal momentum per unit density. From arrival onwards the return
// value is a receipt at impact. No post-impact motion is inferred.
export function flightAt(packet, time) {
  if (!Number.isFinite(time)) {
    throw new RangeError('Supply a finite observation date');
  }
  if (time < packet.time) {
    return null;
  }
  const { side, along, volume, normal, tangent, exit, lip, airborne, arrival } = packet;
  function read(stage, date, z, { x, y, vx, vy }) {
    const extrapolated = packet.leavesFace !== null && date > packet.leavesFace;
    return { stage, time: date, x, y, z, volume, px: volume * vx, py: volume * vy, extrapolated };
  }
  if (time >= arrival) {
    return read('delivered', arrival, 0, impact(side, along, tangent, exit, lip));
  }
  const age = time - packet.time;
  const at = landing(along, age, tangent);
  if (time < airborne) {
    const distance = age * (normal + 0.5 * ACCEL * age);
    const z = CREST - DROP * (distance / RIM);
    return read('coping', time, z, horizontal(side, at, distance, normal + ACCEL * age, tangent));
  }
  const fall = time - airborne;
  const z = Math.max(0, CREST - DROP - 0.5 * G * fall * fall);
  return read('air', time, z, horizontal(side, at, RIM + fall * exit, exit, tangent));
}

// Count each actual release once. At a common date the three destinations
// sum to released volume, and their momenta include the coping impulse.
export function flightInventory(packets, time) {
  if (!Number.isFinite(time)) {
    throw new RangeError('Supply a finite observation date');
  }
  const empty = () => ({ volume: 0, px: 0, py: 0 });
  const released = empty(), impulse = { px: 0, py: 0 };
  const totals = { time, released, impulse, coping: empty(), air: empty(), delivered: empty() };
  for (const packet of packets) {
    const point = flightAt(packet, time);
    if (!point) {
      continue;
    }
    const start = flightAt(packet, packet.time);
    const stage = totals[point.stage];
    released.volume += point.volume;
    released.px += start.px;
    released.py += start.py;
    stage.volume += point.volume;
    stage.px += point.px;
    stage.py += point.py;
    const duration = time >= packet.airborne ? packet.lip : time - packet.time;
    const push = packet.volume * outward(packet.side) * ACCEL * duration;
    if (isEndWall(packet.side)) {
      impulse.px += push;
    } else {
      impulse.py += push;
    }
  }
  return totals;
}
