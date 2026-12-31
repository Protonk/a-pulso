// Tick t is a cut just before the contacts at t. At a decision within
// that tick, partial holds only the actions before the disputed contact.
export const HZ = 120;
export const LAST = 180;
export const SECOND = 84;
export const LIFT = 114;

export function omission(film, { tick, contact, whole }) {
  const first = film.frames[tick]?.find((push) => push.contact === contact);
  if (!first) {
    throw new RangeError('Select a recorded push');
  }
  if (!whole) {
    return [first];
  }
  if (tick !== SECOND || contact !== 'hand' || film.frames.length < LIFT) {
    throw new RangeError('Only the second hand stroke is labelled in this film');
  }
  return film.frames.slice(SECOND, LIFT).map((row, i) => {
    const pushes = row.filter((push) => push.contact === 'hand');
    if (pushes.length !== 1 || pushes[0].tick !== SECOND + i) {
      throw new Error('The second stroke is incomplete or ambiguous');
    }
    return pushes[0];
  });
}

function following(frames, first) {
  const row = frames[first.tick], index = row.indexOf(first);
  if (index + 1 < row.length) {
    return row[index + 1];
  }
  for (let i = first.tick + 1; i < frames.length; i++) {
    if (frames[i].length) {
      return frames[i][0];
    }
  }
  return null;
}

export function canRespond(edit) {
  return edit.tick === SECOND && edit.contact === 'hand' && edit.history !== 'A';
}

// The caller may only supply a live recording whose prefix matched
// the edited replay. All new work is evaluated on the receiving water.
export function branches(film, edit, live = null) {
  const { frames } = film;
  const end = frames.length;
  const original = { frames, partial: [], limit: end };
  if (!edit) {
    return { stage: 'original', plans: [original], omitted: [], limit: end };
  }
  const omitted = omission(film, edit), first = omitted[0];
  const { whole, history = 'B', future, finish } = edit;
  if (
    !['A', 'B'].includes(history) ||
    (history === 'A' && (first.tick !== SECOND || first.contact !== 'hand' || whole))
  ) {
    throw new RangeError('History A is defined for the single tick 84 hand push');
  }
  if (future && !['record', 'respond', 'detach'].includes(future)) {
    throw new RangeError('Unknown continuation');
  }
  const next = following(frames, first);
  const responding = canRespond(edit) && live?.skip === omitted.length &&
    live.frames.length === end && next?.tick === SECOND + 1 && next.contact === 'hoop';
  if (future === 'respond' && !responding) {
    throw new Error('No matching responding pair');
  }
  if (whole && future === 'detach') {
    throw new Error('Choose the intervening hoop pushes before releasing at the lift');
  }
  if (finish && (!whole || !future || !['continue', 'detach'].includes(finish))) {
    throw new Error('Choose the second decision at the end of the stroke');
  }
  const stage = next && !future ? 'ask' : whole && !finish ? 'lift' : 'paired';
  const limit = stage === 'ask' ? next.tick : stage === 'lift' ? LIFT : end;
  const decision = next?.tick ?? end;
  const index = frames[first.tick].indexOf(first);
  function plan(removed) {
    function keep(push, i) {
      if (i < index && history === 'A' && push.contact === 'hoop') {
        return false;
      }
      if (i === index && removed) {
        return false;
      }
      return i <= index || (future && future !== 'detach');
    }
    const rows = frames.map((row, t) => {
      if (t >= limit || (finish === 'detach' && t >= LIFT)) {
        return [];
      }
      if (t < first.tick) {
        return history === 'A' ? row.filter((p) => p.contact !== 'hoop') : row;
      }
      if (t === first.tick) {
        return row.filter(keep);
      }
      if (t >= decision && future === 'detach') {
        return [];
      }
      if (removed && future === 'respond') {
        return live.frames[t];
      }
      return removed && whole && t < LIFT ? row.filter((p) => !omitted.includes(p)) : row;
    });
    const partial = stage === 'ask' && limit === first.tick ? frames[limit].filter(keep) : [];
    return { frames: rows, partial, limit };
  }
  const preview = stage === 'ask' && responding
    ? { recorded: next.load, live: live.frames[decision][0].load }
    : null;
  return {
    stage,
    limit,
    next,
    preview,
    responding,
    omitted,
    plans: [plan(false), plan(true)],
  };
}
