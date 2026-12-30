import { deck, missing, nameRun, ranks, read, six, suits } from './deck.js';
import { face } from './faces.js';

const select = (id) => document.getElementById(id);
const hands = select('hands').querySelectorAll('button');
const plays = select('plays').querySelectorAll('button');
const suitButtons = select('suits').querySelectorAll('button');
const gap = select('gap');
const [previous, next] = select('travel').querySelectorAll('button');
const presets = [
  () => new Set(six),
  () => new Set([...six, 3]),
  () => missing(Number(gap.value)),
  () => missing(-1),
  () => new Set([0, 1, 12]),
];

let suit = suits[0];
let deal = 0;
let hand = presets[deal]();
let high = false;

function explain(lowPlay, highPlay) {
  const low = lowPlay.score !== null;
  const top = highPlay.score !== null;
  if (deal === 0) {
    return 'Only the low ace gets all six cards down. Move it up. What could rescue the two and three?';
  }
  if (deal === 1) {
    return 'The four is worth eighteen. Four points of its own, plus fourteen for freeing the ace. Both plays can still take the five or the ten.';
  }
  if (deal === 3) {
    return 'All thirteen cards are here. Move the ace. The empty place changes ends and the score changes by fourteen.';
  }
  if (deal === 4) {
    return 'K–A–2 asks one ace to play high and low at once. Try either end. The run always breaks at the cut.';
  }
  const intro = deal === 2 ? 'One rank is missing. One end is also empty. ' : '';
  if (low && top) {
    return intro + 'Both plays work. You can take the extra fourteen.';
  }
  if (low || top) {
    return intro + 'Only the ' + (top ? 'high' : 'low') + ' ace allows a complete play.';
  }
  return intro + 'Neither play works. Look for a run that is one or two cards short.';
}

function label(play) {
  return play.runs.map(nameRun).join('  /  ');
}

function press(button, state) {
  button.setAttribute('aria-pressed', String(state));
}

function setGap(rank) {
  gap.value = String(rank);
  hand = presets[2]();
  draw();
}

// Both end buttons refer to the same physical card. Only one can show its face.
const seats = Array.from({ length: 14 }, (_, slot) => {
  const button = document.createElement('button');
  const angle = (slot + 0.5) * Math.PI / 7;
  button.style.left = 50 + 38.9 * Math.sin(angle) + '%';
  button.style.top = 50 - 38.9 * Math.cos(angle) + '%';
  button.addEventListener('click', () => {
    if (slot === 0 || slot === 13) {
      high = !high;
    } else if (deal === 2 && hand.has(slot)) {
      setGap(slot);
      return;
    } else {
      deal = -1;
      if (hand.has(slot)) {
        hand.delete(slot);
      } else {
        hand.add(slot);
      }
    }
    draw();
  });
  select('positions').append(button);
  return button;
});

function draw() {
  const cards = deck.filter((card) => card.suit === suit);
  const options = [read(hand, false), read(hand, true)];
  const play = options[Number(high)];
  const side = high ? 'high' : 'low';
  const held = play.penalty + ' held';
  const score = play.score === null ? held : play.score + ' points';
  select('count').textContent = hand.size + (hand.size === 1 ? ' card' : ' cards');
  select('points').textContent = play.score === null ? '−' + play.penalty : play.score;
  select('caption').textContent = play.score === null ? 'In hand' : 'Points';
  select('summary').textContent = `${suit}, ace ${side}. ${label(play)}. ${score}.`;
  select('lesson').textContent = explain(...options);
  select('travel').hidden = deal !== 2;
  select('omit').textContent = ranks[gap.value];
  gap.setAttribute('aria-valuetext', ranks[gap.value]);
  previous.disabled = gap.value === gap.min;
  next.disabled = gap.value === gap.max;
  hands.forEach((button, i) => press(button, i === deal));
  suitButtons.forEach((button, i) => press(button, suit === suits[i]));

  plays.forEach((button, i) => {
    const option = options[i];
    press(button, i === Number(high));
    button.querySelector('span').textContent = label(option);
    button.querySelector('strong').textContent = option.score ?? 'Incomplete';
  });
  seats.forEach((button, slot) => {
    const card = cards[slot % 13];
    const present = play.slots[slot];
    const ace = card.index === 0;
    const rank = ace ? 'Ace ' + (slot ? 'high' : 'low') : card.rank;
    button.className = present ? 'card' : ace ? 'ghost' : 'empty';
    button.innerHTML = present ? face(card) : ace ? (slot ? 'A↑' : 'A↓') : card.rank;
    const loose = play.loose.includes(slot);
    button.classList.toggle('held', loose);
    const action = ace
      ? 'Move ace ' + (high ? 'low' : 'high')
      : deal === 2 && present
      ? 'Hold out this rank instead'
      : present
      ? 'Remove'
      : 'Add';
    button.setAttribute(
      'aria-label',
      `${rank} of ${suit}, ${present ? loose ? 'held' : 'in run' : 'vacant'}. ${action}.`,
    );
    button.title = action;
  });
}

gap.addEventListener('input', () => setGap(gap.value));
previous.addEventListener('click', () => setGap(Number(gap.value) - 1));
next.addEventListener('click', () => setGap(Number(gap.value) + 1));
hands.forEach((button, i) =>
  button.addEventListener('click', () => {
    deal = i;
    hand = presets[i]();
    draw();
  })
);
plays.forEach((button, i) =>
  button.addEventListener('click', () => {
    high = Boolean(i);
    draw();
  })
);
suitButtons.forEach((button, i) =>
  button.addEventListener('click', () => {
    suit = suits[i];
    draw();
  })
);
draw();
