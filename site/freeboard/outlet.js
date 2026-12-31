// Reuse just the immediate response of the strip. The two sweeps
// already include reflection, so take their depth as a proxy for
// the sealed level. Do not add the arriving momentum a second time.
import { G, Pool } from './fluid.js';
import { solveDischarge } from './wall.js';

function outletHead(excess, depth) {
  const a = 1 / Math.sqrt(G * depth);
  return excess - a * solveDischarge(excess, a);
}

// Like Pool, this carries both half-column momenta and no runoff.
// Each releasing face at a corner uses the same corrected head.
export class OutletPool extends Pool {
  overtop(dt) {
    super.overtop(dt, outletHead);
  }
}
