// A local worker owns the recordings and the two active playheads.
// Send the strip once per edit, and one selected picture per seek.
import { branches, canRespond } from './edit.js';
import { Replay } from './replay.js';
import { matches, recordFilm } from './record.js';

const film = recordFilm();
const alternatives = new Map();
let runs = [], cut, key;

function livePair(edit) {
  if (!edit || !canRespond(edit) || (edit.future && edit.future !== 'respond')) {
    return null;
  }
  const skip = edit.whole ? 30 : 1;
  if (!alternatives.has(skip)) {
    const live = recordFilm({ skip });
    alternatives.set(skip, matches(film, live) ? live : null);
  }
  return alternatives.get(skip);
}

function bar({ tick, contact, impulse }) {
  return { tick, contact, impulse };
}

function row(plan, tick) {
  return tick === plan.limit ? plan.partial : plan.frames[tick];
}

function configure(edit, doses) {
  const live = livePair(edit);
  cut = branches(film, edit, live);
  runs = cut.plans.map((plan, i) => new Replay(plan, doses, runs[i] ?? runs[0]));
  const { stage, limit, responding, preview, next, omitted } = cut;
  return {
    stage,
    limit,
    responding,
    preview,
    next: next && bar(next),
    omitted: omitted.map(bar),
    strips: cut.plans.map((plan) => plan.frames.map((_, t) => row(plan, t).map(bar))),
  };
}

self.onmessage = ({ data }) => {
  try {
    const { edit, doses, column } = data;
    const config = JSON.stringify([edit, doses]);
    let change;
    if (config !== key) {
      change = configure(edit, doses);
      key = config;
    }
    const tick = Math.min(data.tick, cut.limit);
    for (const run of runs) {
      run.seek(tick);
    }
    const run = runs[column];
    const delta = runs.length === 2
      ? runs[1].escaped.slice(0, tick + 1).map((x, t) => (x - runs[0].escaped[t]) * 1e6)
      : null;
    self.postMessage({
      change,
      tick,
      column,
      delta,
      volumes: runs.map((r) => r.pool.escaped * 1e6),
      recovered: runs.map((r) => r.balance.escaped),
      picture: run.picture(),
      pushes: row(run.plan, tick),
    });
  } catch (error) {
    // Drop any partly changed pool. The last frame displayed is still valid.
    key = undefined;
    runs = [];
    self.postMessage({ error: error.message });
  }
};
