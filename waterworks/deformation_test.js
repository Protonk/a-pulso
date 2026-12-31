import assert from 'node:assert/strict';
import { deformation, difference } from './deformation.js';

const near = (x, y, tolerance = 1e-12) => assert.ok(Math.abs(x - y) < tolerance, `${x} vs ${y}`);

function trial(name, subdivisions) {
  const runs = deformation(name, subdivisions);
  for (const { turn, returned } of Object.values(runs)) {
    near(turn.mass, 1);
    near(returned.mass, 1);
  }
  for (const when of ['turn', 'returned']) {
    assert.ok(runs.reconstructed[when].error < runs.donor[when].error);
    assert.ok(runs.reconstructed[when].contrast > runs.donor[when].contrast);
  }
  return runs;
}

Deno.test('a fractional translation adds the predicted donor variance twice', () => {
  const { donor, reconstructed, exact } = trial('shift');
  const initial = exact.returned.varianceX;
  const gain = 18 * (1 / 4) * (3 / 4);
  near(exact.turn.x, 4.5);
  near(donor.turn.x, 4.5);
  near(donor.returned.x, 0);
  near(donor.turn.varianceX, initial + gain);
  near(donor.returned.varianceX, initial + 2 * gain);
  assert.ok(reconstructed.returned.varianceX < initial + gain);
  // Even the exact cell averages change at a half-cell offset.
  assert.ok(exact.turn.contrast < 1);
});

Deno.test('an off-axis quarter turn by three shears ends at a rotated disk', () => {
  const { donor, reconstructed, exact } = trial('rotate');
  near(exact.turn.x, 0);
  near(exact.turn.y, 1);
  near(exact.turn.major, exact.turn.minor);
  near(exact.turn.contrast, 1);
  for (const { turn } of [donor, reconstructed]) {
    assert.ok(turn.major > turn.minor && turn.minor > exact.turn.minor);
  }
  assert.ok(reconstructed.returned.error > 0.23);
  assert.ok(donor.returned.error > 0.48);
});

Deno.test('fold and stretch agree on contrast but disagree on shape', () => {
  const stretch = trial('stretch'), fold = trial('fold');
  for (const key of ['donor', 'reconstructed', 'exact']) {
    const a = stretch[key], b = fold[key];
    near(a.turn.contrast, b.turn.contrast);
    near(a.returned.contrast, b.returned.contrast);
    assert.ok(a.turn.minor < b.turn.minor);
  }
  // Opposite fractional donor shifts commute. Limiting slopes afresh
  // after every shift breaks the symmetry between the two orders.
  near(difference(stretch.donor.final, fold.donor.final), 0);
  near(difference(stretch.reconstructed.final, fold.reconstructed.final), 0.005734307, 1e-9);

  // For |y|<1 a folded radius-three disk cannot reach x=6. At x in
  // [6,7), the two adjoining arm cells have nonzero exact overlaps.
  const a = fold.exact.turn, b = fold.donor.turn, c = fold.reconstructed.turn;
  assert.equal(a.strip[0], 0);
  near(a.strip[1], 0.73987235173, 1e-10);
  near(a.strip[2], 0.63987235173, 1e-10);
  near(b.strip[0], 0.05486657734, 1e-10);
  near(c.strip[0], 0.00106957656, 1e-10);
  assert.ok(Math.abs(c.separation - a.separation) < Math.abs(b.separation - a.separation));
  assert.ok(c.contrast > a.contrast && c.strip[2] > a.strip[2]);

  // A cleaner-looking gap can coexist with a worse reversal.
  const finer = trial('fold', 2);
  assert.ok(finer.donor.turn.strip[0] > b.strip[0]);
  assert.ok(finer.reconstructed.turn.strip[0] < c.strip[0]);
  for (const key of ['donor', 'reconstructed']) {
    assert.ok(finer[key].returned.error > fold[key].returned.error);
  }
});
