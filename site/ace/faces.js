import { ranks } from './deck.js';

const shapes = {
  hearts: 'M0 9C-1 7 -10 1 -10 -4C-10 -10 -3 -12 0 -6C3 -12 10 -10 10 -4C10 1 1 7 0 9Z',
  spades: 'M0 -10C-2 -7 -10 -3 -10 2A5 5 0 0 0 -1 5Q-1 8 -4 10H4Q1 8 1 5A5 5 0 0 0 10 2C10 -3 2 -7 0 -10Z',
  clubs: 'M-3 -1A5 5 0 1 1 3 -1A5 5 0 1 1 1 5Q1 8 4 10H-4Q-1 8 -1 5A5 5 0 1 1 -3 -1Z',
  diamonds: 'M0 -11L8 0L0 11L-8 0Z',
};

function pip(suit, x, y, size, inverted = false) {
  return `<path transform="translate(${x} ${y}) scale(${inverted ? -size : size})" d="${shapes[suit]}"/>`;
}

function court(rank, suit) {
  const crown = rank === 'J' ? 'M24 32L35 20L56 26L56 32Z' : 'M26 32L21 20L33 25L40 15L47 25L59 20L54 32Z';
  const half = `<path fill="#203d48" d="M17 56L24 45Q19 32 31 28H54L56 46L63 56Z"/>
    <path fill="#f4debd" d="M33 30H51V35L55 41H51L49 50H40L32 42Z"/>
    <path fill="#e5b350" d="${crown}"/><path d="M28 30H53V34H28Z"/>
    <path fill="#203d48" d="M42 36H48L46 39H43Z"/>${pip(suit, 27, 43, 0.4)}`;
  return `<rect x="15" y="13" width="50" height="86" fill="#efe9d7" stroke="#bd9f66"/>
    ${half}<g transform="rotate(180 40 56)">${half}</g>${pip(suit, 40, 56, 0.65)}`;
}

function middle(index, suit) {
  const count = index + 1;
  if (count > 10) {
    return court(ranks[index], suit);
  }
  if (count === 1) {
    return pip(suit, 40, 56, 1.6);
  }
  const columns = count < 4 ? [40] : [25, 55];
  const rows = count < 6 ? [23, 89] : count < 9 ? [23, 56, 89] : [20, 44, 68, 92];
  let result = '';
  for (const x of columns) {
    for (const y of rows) {
      result += pip(suit, x, y, 0.8, y > 56);
    }
  }
  if ([3, 5, 9].includes(count)) {
    result += pip(suit, 40, 56, 0.8);
  } else if (count === 7 || count === 8 || count === 10) {
    const y = count === 10 ? 32 : 39;
    result += pip(suit, 40, y, 0.8);
    if (count !== 7) {
      result += pip(suit, 40, 112 - y, 0.8, true);
    }
  }
  return result;
}

export function face(card) {
  const { suit, index, rank } = card;
  const corner = `<text x="10" y="18" font-size="${rank === '10' ? 15 : 18}" text-anchor="middle"
    font-weight="bold">${rank}</text>${pip(suit, 10, 26, 0.48)}`;
  return `<svg viewBox="0 0 80 112" aria-hidden="true" fill="currentColor" class="${suit}">
    ${middle(index, suit)}${corner}<g transform="rotate(180 40 56)">${corner}</g></svg>`;
}
