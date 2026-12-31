// Same interior cuts as addresses.crossings. Compare with the actual
// binary64 products. Dividing x by DX can round a neighbour onto a cut.
import { DX, NX } from '../../site/freeboard/fluid.js';

export function makeCuts() {
  return Float64Array.from({ length: NX - 1 }, (_, i) => (i + 1) * DX);
}

const cuts = makeCuts();

// Keep every launch index, including repeats. Loss takes precedence
// over the coordinates on the surviving pieces of the line.
export function pack(points) {
  if (points.includes(null)) {
    return null;
  }
  if (points.length > 2 ** 31) {
    throw new RangeError('Launch indices must fit signed 32-bit integers');
  }
  const line = new Float64Array(points.length);
  for (let i = 0; i < line.length; i++) {
    const { x } = points[i];
    if (!Number.isFinite(x)) {
      throw new RangeError('Invalid line coordinate');
    }
    line[i] = x;
  }
  return line;
}

// The kernels take pack(points) and emit the same interleaved Int32 records.
export function unpack(events) {
  if (events === null) {
    return null;
  }
  const result = [];
  for (let i = 0; i < events.length; i += 4) {
    result.push({ face: events[i], from: events[i + 1], to: events[i + 2], direction: events[i + 3] });
  }
  return result;
}

class Events {
  constructor(pointFirst) {
    this.records = new Int32Array(128);
    this.end = 0;
    this.offsets = pointFirst ? new Uint32Array(NX) : null;
  }

  add(face, from, to, direction) {
    if (this.end === this.records.length) {
      const larger = new Int32Array(2 * this.end);
      larger.set(this.records);
      this.records = larger;
    }
    if (this.offsets) {
      this.offsets[face]++;
    }
    this.records[this.end++] = face;
    this.records[this.end++] = from;
    this.records[this.end++] = to;
    this.records[this.end++] = direction;
  }

  finish() {
    const { records, end, offsets } = this;
    if (!offsets || !end) {
      return records.slice(0, end);
    }
    let start = 0;
    for (let face = 1; face < NX; face++) {
      const count = offsets[face];
      offsets[face] = start;
      start += count;
    }
    const result = new Int32Array(end);
    for (let i = 0; i < end; i += 4) {
      const face = records[i], j = 4 * offsets[face]++;
      result[j] = face;
      result[j + 1] = records[i + 1];
      result[j + 2] = records[i + 2];
      result[j + 3] = records[i + 3];
    }
    return result;
  }
}

export function exhaustive(line) {
  if (line === null) {
    return null;
  }
  const events = new Events(false);
  for (let i = 0; i < cuts.length; i++) {
    const cut = cuts[i];
    let last = 0, from = -1;
    for (let to = 0; to < line.length; to++) {
      const side = Math.sign(line[to] - cut);
      if (side !== 0) {
        if (side * last < 0) {
          events.add(i + 1, from, to, side);
        }
        last = side;
        from = to;
      }
    }
  }
  return events.finish();
}

// Number of cuts strictly to the left of x.
function left(x) {
  let lo = 0, hi = cuts.length;
  while (lo < hi) {
    const mid = (lo + hi) >>> 1;
    if (cuts[mid] < x) {
      lo = mid + 1;
    } else {
      hi = mid;
    }
  }
  return lo;
}

export function range(line) {
  if (line === null) {
    return null;
  }
  const events = new Events(true);
  let before = -1, a = line.length ? left(line[0]) : 0;
  for (let to = 1; to < line.length; to++) {
    const previous = line[to - 1], x = line[to];
    if (x === previous) {
      continue;
    }
    const b = left(x), rising = x > previous, direction = rising ? 1 : -1;
    // Only a cut at the departure point can reach back past to-1.
    // Ignore the entire run on that cut and compare the two strict sides.
    const touch = cuts[a] === previous;
    if (touch && before >= 0 && (line[before] < previous) === rising) {
      events.add(a + 1, before, to, direction);
    }
    const start = rising ? a + Number(touch) : b + Number(cuts[b] === x);
    const end = rising ? b : a;
    for (let i = start; i < end; i++) {
      events.add(i + 1, to - 1, to, direction);
    }
    before = to - 1;
    a = b;
  }
  return events.finish();
}

// An even rank 2*i lies strictly above i cuts. An odd rank 2*i+1
// is exactly on cuts[i]. These integers retain all strict comparisons.
// The count pass saves the ranks. The write pass needs no new searches.
function spans(ranks, line, visit) {
  let before = -1;
  for (let to = 0; to < ranks.length; to++) {
    if (line) {
      const x = line[to], i = left(x);
      ranks[to] = 2 * i + Number(cuts[i] === x);
    }
    if (to === 0 || ranks[to - 1] === ranks[to]) {
      continue;
    }
    const a = ranks[to - 1], b = ranks[to], direction = a < b ? 1 : -1;
    // Only an odd departure can bridge a run of neutral samples.
    if ((a & 1) && before >= 0 && (ranks[before] < a) === (a < b)) {
      const i = a >>> 1;
      visit(i, i + 1, before, to, direction);
    }
    // All cuts strictly between the two ranks have the same labels.
    const first = (Math.min(a, b) + 1) >>> 1, stop = Math.max(a, b) >>> 1;
    if (first < stop) {
      visit(first, stop, to - 1, to, direction);
    }
    before = to - 1;
  }
}

export function count(line) {
  if (line === null) {
    return null;
  }
  const ranks = new Uint16Array(line.length);
  const delta = new Int32Array(NX);
  spans(ranks, line, (first, stop) => {
    delta[first]++;
    delta[stop]--;
  });
  // The first prefix sum counts crossings per cut. The second locates
  // the first record for each cut. Reuse the signed difference buffer.
  const offsets = new Uint32Array(delta.buffer);
  let size = 0, total = 0;
  for (let i = 0; i < cuts.length; i++) {
    size += delta[i];
    offsets[i] = total;
    total += size;
  }
  if (total > 0xffffffff) {
    throw new RangeError('Event offsets must fit unsigned 32-bit integers');
  }
  offsets[cuts.length] = total;
  return { ranks, offsets, total };
}

// Each cut owns its final interval. Walk the launches in order so each
// write lands at its final address. A fresh cursor keeps the plan reusable.
export function emit(plan) {
  if (plan === null) {
    return null;
  }
  const { ranks, offsets, total } = plan;
  const next = offsets.slice(), records = new Int32Array(4 * total);
  spans(ranks, null, (first, stop, from, to, direction) => {
    for (let i = first; i < stop; i++) {
      const j = 4 * next[i]++;
      records[j] = i + 1;
      records[j + 1] = from;
      records[j + 2] = to;
      records[j + 3] = direction;
    }
  });
  return records;
}

export function direct(line) {
  return emit(count(line));
}

// Row k marks the first k cuts. Bit zero in word zero is face 1.
const words = Math.ceil(cuts.length / 32);
export function makePrefixes() {
  const rows = new Uint32Array((cuts.length + 1) * words);
  for (let i = 0; i < cuts.length; i++) {
    const row = (i + 1) * words;
    rows.copyWithin(row, row - words, row);
    rows[row + (i >>> 5)] |= 1 << (i & 31);
  }
  return rows;
}

const prefixes = makePrefixes();

export function masks(line) {
  if (line === null) {
    return null;
  }
  const events = new Events(true);
  const positive = new Uint32Array(words), negative = new Uint32Array(words);
  let before = -1;
  for (let to = 0; to < line.length; to++) {
    const x = line[to];
    if (to > 0 && x === line[to - 1]) {
      continue;
    }
    const count = left(x), lo = count * words, hi = cuts[count] === x ? lo + words : lo;
    for (let w = 0; w < words; w++) {
      const plus = prefixes[lo + w], minus = prefixes[cuts.length * words + w] ^ prefixes[hi + w];
      let changed = (plus & negative[w]) | (minus & positive[w]);
      // Equality sets neither bit, so that cut keeps its last strict sign.
      positive[w] = plus | (positive[w] & ~minus);
      negative[w] = minus | (negative[w] & ~plus);
      while (changed) {
        const bit = changed & -changed;
        const i = 32 * w + 31 - Math.clz32(bit);
        const from = line[to - 1] === cuts[i] ? before : to - 1;
        events.add(i + 1, from, to, (plus & bit) ? 1 : -1);
        changed ^= bit;
      }
    }
    before = to - 1;
  }
  return events.finish();
}
