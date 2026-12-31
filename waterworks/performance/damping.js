// deno run --allow-read=DIR waterworks/performance/damping.js DIR
// Read damping.exe --export files. Both passes use the captured basis.
const columns = 192 * 96, n = 8;
const [dir] = Deno.args;
if (!dir || Deno.args.length !== 1) {
  throw new Error('Choose the directory of damping buffers');
}

function read(name, length = columns * n) {
  const path = `${dir}/damping-8.${name}.f64`;
  const bytes = Deno.readFileSync(path);
  if (bytes.byteLength !== 8 * length) {
    throw new Error(`Expected ${length} binary64 entries in ${path}`);
  }
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const values = Float64Array.from({ length }, (_, i) => view.getFloat64(8 * i, true));
  if (!values.every(Number.isFinite)) {
    throw new Error(`Nonfinite value in ${path}`);
  }
  return values;
}

const basis = read('basis', n * n), clocks = read('clock', columns), factors = read('factor');
const local = Float64Array.from({ length: columns * n }, (_, i) => {
  const w = 2 * (i % n) + 1;
  return Math.exp(-w * w * clocks[Math.floor(i / n)]);
});

function dot(row, values, start) {
  let sum = 0;
  for (let j = 0; j < n; j++) {
    sum += basis[n * row + j] * values[start + j];
  }
  return sum;
}

function replay(input, decay) {
  const modes = new Float64Array(n), output = new Float64Array(input.length);
  for (let start = 0; start < input.length; start += n) {
    for (let i = 0; i < n; i++) {
      modes[i] = 2 / n * dot(i, input, start) * decay[start + i];
    }
    // Column.damp uses row j of the stored matrix in the second pass.
    for (let j = 0; j < n; j++) {
      output[start + j] = dot(j, modes, 0);
    }
  }
  return output;
}

// Count exact binary64 mismatches, including opposite signs of zero.
function report(label, slot, reference, actual) {
  const a = new BigUint64Array(reference.buffer), b = new BigUint64Array(actual.buffer);
  let first = -1, worst = -1, count = 0, bits = 0, maximum = 0;
  for (let i = 0; i < a.length; i++) {
    if (a[i] === b[i]) {
      continue;
    }
    if (count === 0) {
      first = i;
    }
    count++;
    for (let mask = a[i] ^ b[i]; mask; mask &= mask - 1n) {
      bits++;
    }
    const error = Math.abs(reference[i] - actual[i]);
    if (worst < 0 || error > maximum) {
      maximum = error;
      worst = i;
    }
  }
  const hex = (word) => '0x' + word.toString(16).padStart(16, '0');
  function example(which, i) {
    console.log(
      `  ${which} at cell ${Math.floor(i / n)}, ${slot} ${i % n}.`,
      `OCaml ${reference[i]} (${hex(a[i])}), Deno ${actual[i]} (${hex(b[i])}).`,
    );
  }
  console.log(
    `${label}  ${count}/${a.length} entries differ, ${bits} flipped bits, max absolute error ${maximum}.`,
  );
  if (first >= 0) {
    example('First difference', first);
    if (worst !== first) {
      example('Largest difference', worst);
    }
  }
  return count;
}

console.log('Deno', Deno.version.deno, 'V8', Deno.version.v8, Deno.build.target);
console.log('Captured basis, zero-based cell, mode and slab indices. All comparisons use OCaml output.');
report('Math.exp factors', 'mode', factors, local);
let remaining = 0;
for (const field of ['u', 'v']) {
  const input = read(field + '-in'), output = read(field + '-out');
  report(field + ' with Math.exp', 'slab', output, replay(input, local));
  remaining += report(field + ' with captured factors', 'slab', output, replay(input, factors));
}
if (remaining) {
  console.log('Differences persist with captured factors. Check product and dot rounding on both backends.');
} else {
  console.log('Captured factors reproduce both OCaml velocity fields bit for bit on this run.');
}
