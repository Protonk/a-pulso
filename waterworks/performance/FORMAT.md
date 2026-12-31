# Running the same inputs on another backend

[Record a run](README.md#make-a-record). Use its `buffers` directory
as the exchange format. Keep that directory with the measurement when
moving between machines. Regenerating on a different runtime can change
the water before a kernel even sees it.

All buffers are flat, headerless, little-endian arrays. Suffixes
`.f64`, `.i32` and `.u32` mean binary64, signed 32-bit and unsigned
32-bit respectively. [fixtures.js](fixtures.js) creates the fold
and spill buffers. Its `manifest.json` version 1 gives dimensions,
strides, final sends and element and byte counts for those files.
The [cube executable](cube.ml) adds six files described below.

## Fold

Read `cuts.f64` once. Its 191 entries are the actual products
`face * DX` at faces 1 through 191. Read each `NAME.x.f64` in
launch order. The expected `NAME.events.i32` has four consecutive
integers per event, no padding.

| Name | Samples | Events | What it tests |
| --- | ---: | ---: | --- |
| attached | 513 | 17 | Three crossings at cut 180 |
| detached | 513 | 12 | One crossing there |
| zigzag | 513 | 97,792 | Every pair crosses every cut |
| touch | 64 | 206 | Neutral runs at cuts and their closest floating neighbours |

1. The first integer is a one-based face number.
2. The next two are zero-based launch indices, from and to.
3. The last is +1 for arrival on the greater side and −1 for
   arrival on the lesser side.

Sort by face, then by arrival index. Equality leaves the last
strict side and its launch index intact. The [reference](../addresses.js)
invalidates the entire line if a point is lost. These files contain
only intact lines. The [tests](fold_test.js) also cover missing points,
nonfinite coordinates and long ties.

The [range search](fold.js) counts cuts strictly to the left of each
sample by binary search. Emit strictly interior cuts between consecutive
positions, then account for any crossing on departure from a neutral
run. The masks method reads two rows of a 192 × 6 table of unsigned
32-bit words. Row k sets the first k valid cut bits. Bit zero of word
zero denotes face 1. The final word has one unused high bit. Keep both
strict sides across a touch. Both methods restore order by a stable
scatter. Compare all output bytes before timing.

A port can determine the exact ordering of nonnegative binary64 inputs
by comparing their high and low unsigned words lexicographically.
Canonicalize both signed zeros first. This option only covers finite
nonnegative coordinates. It needs no conversion of a position to a
cell centre. The [native reader](native_fold.ml) exercises the contract.

## Fixed release

There are 192 × 96 cells. Cell `k = 192 * row + column` has upper
address k and lower address k + 18432. Read 16 chronological sweeps
numbered 00 through 15. A positive face points right for stride 1
and down for stride 192. Use the chronological strides from the manifest.

| File | Elements | Meaning |
| --- | ---: | --- |
| NN.face.f64 | 36,864 | Signed fraction of donor water crossing the positive face |
| NN.exchange.f64 | 18,432 | Signed fraction changing half after horizontal transport |
| terminal.f64 | 36,864 | Selected fraction sent out on the final discharge |
| response.f64 | 36,864 | Scalar source weight for every address |
| support.u32 | 36,864 | Bit j marks existence of a path changing half j times |
| NN.order.f64 | 36,864 | Coefficient field for j = NN, 00 through 16 |

At face i with stride s, positive f sends from i to i+s,
negative f from i+s to i. At cell k positive exchange sends down,
negative exchange up. Zero means no send. The rest stays.
The final three sends all leave through the upper half. No earlier
spill, changed gate or edit is admitted by this fixture.

Start backward propagation with the terminal field at order zero.
Reverse equalization first and then the faces. Use a separate
provisional field so all donors read the same instant. A half
change multiplies by z. Horizontal edges and waits keep the order.
See [the calculations](SPILL.md). Preserve the operation order of
the chosen reference. Scalar and polynomial kernels have different
rounding histories. Compare scalar results with `response.f64`,
coefficient arrays with their corresponding order files and bit masks
with `support.u32`. Replacing a negative residual by zero can break
scalar equivalence. A rounded zero alone cannot establish lack of a path.

## Stretch cube

For n = 8 and 16, read each `cube-NAME` below with NAME starting
with the decimal n. Index by unsigned word, with bit zero acting
first and a set bit meaning M. Inputs are all words from 0 through
$2^n-1$. The [integer equations](CUBE.md) also specify the initial
state and the amount of labelled water supplied at each step.

| Suffix after cube-n | Elements | Meaning |
| --- | ---: | --- |
| .prefix.i32 | $2^{n/2}$ | Full P interface after n/2 steps, scaled by $2^{n/2}$ |
| .answers.i32 | $2^n$ | Upper P at the end, scaled by $2^n$ |
| .coefficients.i32 | $2^n$ | Signed subset coefficients, same final scale |

For example `cube-16.prefix.i32` has 256 entries indexed by the low
eight bits. Then execute the remaining eight decisions. The
prefix may exceed the width of a cell. Never cap it prematurely.
Direct, prefix and full lookup must all return the same answer for
every word. Include build cost for a changed initial state.

## Record a comparison

Retain the code revision, fixture manifest, host, runtime, backend,
numeric types and compiler settings. Check exact outputs first.
Report table construction, buffer movement, kernel execution and
end-to-end elapsed time separately, including whatever wait makes
the results readable. Keep raw batch counts and times. Record a
different arithmetic rule separately if exact replay fails. The
reference timings include producing the ordered output in host
memory. They say nothing about device throughput or player FPS.
