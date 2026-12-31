// node examples/freeboard/flight.mjs
import assert from 'node:assert/strict';
import { CREST, DROP, L, RIM, W } from '../../site/freeboard/dimensions.js';
import { ACCEL, flight, flightAt, flightInventory, release } from '../../site/freeboard/flight.js';
import { DT, DX, G, rimCell } from '../../site/freeboard/fluid.js';
import { Runoff, World } from '../../site/freeboard/runoff.js';

const near = (x, y, eps = 2e-14) => assert.ok(Math.abs(x - y) <= eps, `${x} vs ${y}`);
const lane = 48, along = (lane + 0.5) * DX;
const event = { time: 0.037, side: 1, along, volume: 0.002, normal: 0.36, tangent: 0.42 };
const p = release(event);
assert.ok(Object.isFrozen(p));
assert.equal(flightAt(p, 0), null);
const start = flightAt(p, p.time);
assert.equal(start.stage, 'coping');
assert.equal(start.z, CREST);
assert.equal(start.x, L);
assert.equal(start.y, along);
near(start.px, p.normal * p.volume);
near(start.py, p.tangent * p.volume);
const rim = flightAt(p, p.airborne);
assert.equal(rim.stage, 'air');
near(rim.x, L + RIM);
near(rim.z, CREST - DROP);
near(rim.px / p.volume, p.normal + p.lip * ACCEL);
near((p.exit ** 2 - p.normal ** 2) / 2, G * DROP);
const midair = flightAt(p, p.airborne + flight / 2);
near(midair.z, (CREST - DROP) * 0.75);
near(midair.x, L + RIM + p.exit * flight / 2);
const receipt = flightAt(p, p.arrival);
assert.equal(receipt.extrapolated, false);
const corner = release({ ...event, time: 0, along: 0.01, normal: 0.1, tangent: -2 });
near(corner.leavesFace, 0.005);
assert.equal(flightAt(corner, 0).extrapolated, false);
assert.equal(flightAt(corner, 0.2).extrapolated, true);
assert.equal(flightAt(corner, corner.arrival).extrapolated, true);
assert.equal(receipt.stage, 'delivered');
assert.equal(receipt.time, p.arrival);
assert.equal(receipt.z, 0);
near(receipt.y, along + (p.arrival - p.time) * p.tangent);
assert.equal(flightAt(p, p.arrival - 1e-9).stage, 'air');
assert.deepEqual(flightAt(p, p.arrival + 1), receipt);
assert.ok(!Number.isInteger(p.arrival / DT));

// Equal volume and opposite tangent at one place give separate destinations
// even though the total tangential momentum vanishes at every date.
const opposite = release({ ...event, tangent: -p.tangent });
const other = flightAt(opposite, p.arrival);
near(other.y + receipt.y, 2 * along);
assert.ok(other.y < along && receipt.y > along);
near(other.py, -receipt.py);
const pair = flightInventory([p, opposite], p.arrival);
near(pair.delivered.volume, 2 * p.volume);
near(pair.delivered.py, 0);
const merged = new Runoff();
for (const parcel of [p, opposite]) {
  merged.emit(0, parcel.side, lane, parcel.volume, parcel.normal, parcel.tangent, 0.02);
}
assert.equal(merged.count, 1);
near(merged.cross[merged.active[0]], 0);
console.log('Landing date (s), two along-wall coordinates (m)', p.arrival, other.y, receipt.y);

// Unsynchronised releases, including one in the future. At a single date
// all three destinations are occupied. Re-reading the past changes nothing.
const packets = [
  release({ ...event, time: p.arrival - 0.1, side: 0, normal: 0 }),
  release({ ...event, time: p.arrival + 0.1, side: 3 }),
  p,
  release({ ...event, time: p.time + 0.2, side: 2 }),
];
for (const time of [5, p.arrival, 0, 0.3, p.arrival + 0.1, p.time]) {
  const { released, impulse, coping, air, delivered } = flightInventory(packets, time);
  near(released.volume, coping.volume + air.volume + delivered.volume);
  near(released.px + impulse.px, coping.px + air.px + delivered.px);
  near(released.py + impulse.py, coping.py + air.py + delivered.py);
  if (time === p.arrival) {
    for (const stage of [coping, air, delivered]) {
      near(stage.volume, p.volume);
    }
    near(released.volume, 3 * p.volume);
  }
}
assert.deepEqual(flightAt(p, p.time), start);

// Compare a real one-face release with the tick outlet before deck transport.
// The outlet posts the same impact at the first tick on or after arrival.
function outlet(side, shear) {
  const pool = new World(), k = rimCell(side, lane), old = pool.runoff;
  pool.tick = 17;
  pool.h[k] = 1.5;
  pool.sx[k] = 0.75;
  pool.sy[k] = shear;
  const send = pool.out;
  let packet;
  pool.out = (wall, slot, volume, normal, tangent, head) => {
    assert.equal(wall, side);
    assert.equal(slot, lane);
    packet = release({ time: pool.time, side: wall, along, volume, normal, tangent });
    send(wall, slot, volume, normal, tangent, head);
  };
  pool.overtop(DT);
  assert.equal(old.count, 1);
  const emitted = flightAt(packet, pool.time);
  near(emitted.volume, (1.5 - pool.h[k]) * DX ** 2);
  near(emitted.px, -pool.mx[k] * DX ** 2);
  near(emitted.py, -pool.my[k] * DX ** 2);
  const end = flightAt(packet, packet.arrival);
  const post = Math.ceil(packet.arrival / DT);
  old.advance(post - 1);
  assert.equal(old.count, 1);
  const deposit = old.ground.deposit.bind(old.ground);
  old.ground.deposit = (x, y, volume, vx, vy) => {
    assert.ok(x < 0 || x > L || y < 0 || y > W);
    near(x, end.x);
    near(y, end.y);
    near(volume, end.volume);
    near(volume * vx, end.px);
    near(volume * vy, end.py);
    return deposit(x, y, volume, vx, vy);
  };
  old.advance(post);
  assert.equal(old.count, 0);
  near(old.inventory(post * DT).ground, end.volume);
  return { end, inside: pool.my[k] };
}
for (const side of [0, 2, 3]) {
  outlet(side, -0.75);
}

// Same head and zero initial mean at the right wall. A change of sign
// in the layer contrast changes the two momenta without changing the loss.
const plus = outlet(1, 0.75), minus = outlet(1, -0.75);
assert.equal(plus.end.volume, minus.end.volume);
assert.equal(plus.end.time, minus.end.time);
near(plus.end.py, 0.5 * plus.end.volume);
near(minus.end.py, -plus.end.py);
assert.ok(plus.inside < 0 && minus.inside > 0);
console.log('Common loss (m³), surviving momenta (m²/s)', plus.end.volume, plus.inside, minus.inside);

for (
  const invalid of [
    { time: -1 },
    { time: 1e30 },
    { side: 4 },
    { along: W + 1 },
    { volume: 0 },
    { normal: -1 },
    { tangent: NaN },
  ]
) {
  assert.throws(() => release({ ...event, ...invalid }), RangeError);
}
assert.throws(() => flightAt(p, NaN), RangeError);
assert.throws(() => flightInventory([], Infinity), RangeError);
