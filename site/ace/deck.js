// One copy of each rank in each suit. Slots, unlike cards, include both endpoints.
export const suits = ['hearts', 'spades', 'diamonds', 'clubs'];
export const ranks = ['A', '2', '3', '4', '5', '6', '7', '8', '9', '10', 'J', 'Q', 'K'];
export const deck = suits.flatMap((suit) => ranks.map((rank, index) => ({ suit, rank, index })));
export const six = [0, 1, 2, 10, 11, 12];

export function value(slot) {
  return slot === 13 ? 15 : Math.min(10, slot + 1);
}

export function lift(hand, high) {
  return Array.from({ length: 14 }, (_, slot) => {
    if (slot === (high ? 0 : 13)) {
      return false;
    }
    return hand.has(slot % 13);
  });
}

export function read(hand, high) {
  const slots = lift(hand, high);
  const runs = [];
  let points = 0;
  for (let slot = 0; slot < slots.length; slot++) {
    if (slots[slot]) {
      if (!slots[slot - 1]) {
        runs.push([]);
      }
      runs.at(-1).push(slot);
      points += value(slot);
    }
  }
  const loose = runs.filter((run) => run.length < 3).flat();
  const penalty = loose.reduce((sum, slot) => sum + value(slot || 13), 0);
  return { slots, runs, loose, penalty, score: loose.length ? null : points };
}

export function missing(rank) {
  return new Set(ranks.map((_, index) => index).filter((index) => index !== rank));
}

export function nameRun(run) {
  return run.map((slot) => ranks[slot % 13]).join('–');
}
