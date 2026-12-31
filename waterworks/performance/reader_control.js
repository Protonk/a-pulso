// Independent full-grid scan of a captured chronological history.
// Bit j is order j in either half, including when a weight underflows.
import { DX, NX, NY } from '../../site/freeboard/fluid.js';

const cells = NX * NY;

function canWait(left, right) {
  const sum = left + right;
  if (sum !== 1) {
    return sum < 1;
  }
  // TwoSum recovers the sign of the residual even if a small
  // positive retention rounded out of the sum of the departures.
  const b = sum - left;
  return (left - (sum - b)) + (right - b) < 0;
}

export function control(records) {
  if (records.length > 64 || !records.at(-1)?.exits) {
    throw new RangeError('Expected at most 63 stages and a final discharge');
  }
  const bits = new BigUint64Array(2 * cells), via = new BigUint64Array(2 * cells);
  for (let k = records.length - 1; k >= 0; k--) {
    const { exits, face, stride, exchange } = records[k];
    if (exits) {
      for (const { cell, depth, lost, selected } of exits) {
        // Refill from below can reach a later send. It cannot reach
        // the send that caused this refill, even on a full withdrawal.
        const later = bits[cell];
        if (lost > 0) {
          bits[cell + cells] |= later << 1n;
        }
        bits[cell] = lost < depth * (DX * DX) / 2 ? later : 0n;
        if (selected > 0) {
          bits[cell] |= 1n;
        }
      }
      continue;
    }

    // Each donor can stay in its half. At most one direction in a
    // column admits a change of half on this sweep.
    via.set(bits);
    for (let i = 0; i < cells; i++) {
      if (exchange[i] > 0) {
        via[i] |= bits[i + cells] << 1n;
      } else if (exchange[i] < 0) {
        via[i + cells] |= bits[i] << 1n;
      }
    }
    // Read both possible destinations from the same provisional field.
    // The last face of each row or column has zero flux in a capture.
    for (let i = 0; i < bits.length; i++) {
      const left = Math.max(0, -(face[i - stride] ?? 0)), right = Math.max(0, face[i]);
      let mask = canWait(left, right) ? via[i] : 0n;
      if (left > 0) {
        mask |= via[i - stride];
      }
      if (right > 0) {
        mask |= via[i + stride];
      }
      bits[i] = mask;
    }
  }
  return bits;
}
