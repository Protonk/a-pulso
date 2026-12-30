// Compare the run scanner with Ace.Complete for every subset of one suit.
import assert from 'node:assert/strict';
import { deck, missing, ranks, read, six } from '../../site/ace/deck.js';

assert.equal(deck.length, 52);
assert.equal(new Set(deck.map((card) => card.suit + card.rank)).size, 52);

for (let mask = 0; mask < 8192; mask++) {
  const hand = new Set();
  for (let i = 0; i < ranks.length; i++) {
    if (mask & (1 << i)) {
      hand.add(i);
    }
  }
  for (const high of [false, true]) {
    const table = new Set(Array.from(hand, (i) => high && !i ? 13 : i));
    const covered = new Set();
    for (let j = 0; j < 12; j++) {
      if (table.has(j) && table.has(j + 1) && table.has(j + 2)) {
        covered.add(j);
        covered.add(j + 1);
        covered.add(j + 2);
      }
    }
    let score = 0;
    let penalty = 0;
    const play = read(hand, high);
    for (const j of table) {
      const value = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 10, 10, 15][j];
      score += value;
      if (!covered.has(j)) {
        penalty += j === 0 ? 15 : value;
      }
    }
    assert.deepEqual(new Set(play.runs.flat()), table);
    assert.equal(play.penalty, penalty);
    assert.equal(play.score, covered.size === hand.size ? score : null);
  }
}

function plays(hand) {
  return [false, true].map((high) => read(hand, high).score);
}

assert.deepEqual(plays(new Set(six)), [36, null]);
assert.deepEqual(plays(new Set([...six, 3])), [40, 54]);
assert.deepEqual(plays(new Set([12, 0, 1])), [null, null]);
assert.deepEqual(plays(missing(-1)), [85, 99]);
for (let i = 2; i <= 13; i++) {
  const [low, high] = plays(missing(i - 1));
  assert.equal(low !== null, i === 13 || (i >= 4 && i <= 10));
  assert.equal(high !== null, i === 2 || (i >= 5 && i <= 11));
}
console.log('Checked both ends for 8192 hands.');
