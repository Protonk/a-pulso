// All saved water is between ticks, before the next dose or contact.
// Only the last displayed cut may also include part of a contact row.
import { firstLane, NX, NY, Pool, rimCell } from '../freeboard/fluid.js';
import { Traces } from '../freeboard/traces.js';
import { applyPush } from './record.js';
import { observeSweeps } from './transfers.js';
import { discharge, transport } from './dye.js';
import { doseAt } from './dose.js';
import { HZ } from './edit.js';

const fields = ['h', 'mx', 'my', 'sx', 'sy'];
const interval = 15;

// Advance a fresh Traces generator from its own seed. Each run's
// water carries its own tips through every accepted solver step.
function light(saved) {
  const tips = new Traces();
  const draw = tips.random;
  tips.draws = saved?.draws ?? 0;
  for (let i = 0; i < tips.draws; i++) {
    draw();
  }
  tips.random = () => {
    tips.draws++;
    return draw();
  };
  if (saved) {
    tips.marks = structuredClone(saved.marks);
    tips.next = saved.next;
  }
  return tips;
}

function shared(a, b) {
  const stop = Math.min(a.limit, b.limit);
  for (let t = 0; t < stop; t++) {
    const left = a.frames[t], right = b.frames[t];
    if (left.length !== right.length || left.some((p, i) => p !== right[i])) {
      return t;
    }
  }
  return stop;
}

export class Replay {
  constructor(plan, doses = [], previous = null) {
    this.plan = plan;
    this.doses = doses;
    this.inks = doses.map((dose) => doseAt(dose, HZ));
    this.pool = new Pool();
    this.tips = light();
    this.escaped = [0];
    this.work = [];
    this.saved = new Map();
    this.partial = false;
    this.balance = { offered: 0, delivered: 0, escaped: 0 };
    const exits = [];
    this.observe = {
      afterSpill: (pool, dt) => {
        this.tips.afterSpill(pool, dt);
        if (this.dye && exits.length) {
          const { recovered } = discharge(this.dye, exits);
          for (const mg of recovered) {
            this.balance.escaped += mg;
          }
          exits.length = 0;
        }
      },
    };
    if (doses.length) {
      this.dye = new Float64Array(2 * NX * NY);
      const scratch = new Float64Array(this.dye.length);
      Object.assign(this.observe, observeSweeps((s) => transport(this.dye, s, scratch)));
      this.pool.out = (side, lane, volume) => {
        const cell = rimCell(side, lane);
        exits.push({ cell, face: firstLane(side) + lane, volume, depth: this.pool.h[cell] });
      };
    }
    this.save();
    if (previous) {
      // Share immutable checkpoints through the first different input.
      // If the dose program changed, share only the entirely clear prefix.
      const starts = (d) => d.tick ?? Math.floor(d.from * HZ);
      const clear = JSON.stringify(previous.doses) === JSON.stringify(doses)
        ? Infinity
        : Math.min(...previous.doses.map(starts), ...doses.map(starts));
      const through = Math.min(shared(previous.plan, plan), clear);
      for (const [tick, saved] of previous.saved) {
        if (tick <= through) {
          this.saved.set(tick, saved);
        }
      }
      this.escaped = previous.escaped.slice(0, through + 1);
      this.work = previous.work.slice(0, through);
    }
  }

  save() {
    const p = this.pool, t = this.tips;
    const state = {
      tick: p.tick,
      escaped: p.escaped,
      marks: structuredClone(t.marks),
      next: t.next,
      draws: t.draws,
      dye: this.dye?.slice(),
      balance: { ...this.balance },
    };
    for (const name of fields) {
      state[name] = p[name].slice();
    }
    this.saved.set(p.tick, state);
  }

  restore(state) {
    const p = this.pool;
    for (const name of fields) {
      p[name].set(state[name]);
    }
    p.escaped = state.escaped;
    p.tick = state.tick;
    this.partial = false;
    this.tips = light(state);
    if (this.dye) {
      if (state.dye) {
        this.dye.set(state.dye);
      } else {
        this.dye.fill(0);
      }
    }
    this.balance = { ...state.balance };
  }

  dose(dye, balance) {
    for (const apply of this.inks) {
      const { offered, delivered } = apply(dye, this.pool.tick);
      balance.offered += offered;
      balance.delivered += delivered;
    }
  }

  push(row) {
    this.dose(this.dye, this.balance);
    this.work[this.pool.tick] = row.map((p) => applyPush(this.pool, p));
  }

  seek(tick) {
    const { frames, limit, partial } = this.plan;
    if (!Number.isInteger(tick) || tick < 0 || tick > limit) {
      throw new RangeError('Seek outside this continuation');
    }
    const p = this.pool;
    let latest = tick - tick % interval;
    while (!this.saved.has(latest)) {
      latest -= interval;
    }
    if (p.tick > tick || p.tick < latest) {
      this.restore(this.saved.get(latest));
    }
    while (p.tick < tick) {
      this.push(frames[p.tick]);
      p.step(this.observe);
      this.tips.illuminate(p);
      this.escaped[p.tick] = p.escaped;
      if (p.tick % interval === 0 && !this.saved.has(p.tick)) {
        this.save();
      }
    }
    if (tick === limit && partial.length && !this.partial) {
      this.push(partial);
      this.partial = true;
    }
    return this;
  }

  // Include a dose at the playhead in the picture, before its first
  // transport. Commit it to the rolling inventory when the tick plays.
  picture() {
    const { h } = this.pool;
    const dye = this.dye?.slice(), balance = { ...this.balance };
    if (dye && !this.partial) {
      this.dose(dye, balance);
    }
    balance.remaining = dye ? dye.reduce((sum, mg) => sum + mg, 0) : 0;
    balance.retained = balance.offered - balance.delivered;
    balance.residual = balance.delivered - balance.escaped - balance.remaining;
    if (!(Math.abs(balance.residual) <= balance.delivered * 1e-10)) {
      throw new Error('The dye inventory failed at tick ' + this.pool.tick);
    }
    return { h, marks: this.tips.marks, dye, balance };
  }
}
