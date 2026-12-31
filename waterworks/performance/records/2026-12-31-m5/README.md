# First performance record

Measured 31 December 2026 on an Apple M5, arm64, macOS 26.7.1, at
[cd9d2b0](https://github.com/Protonk/a-pulso/commit/cd9d2b00755bbb87ba1049ac2881d6fba6767619).
See the [runtime versions](environment.txt), [Deno samples](deno.txt),
[native fold samples](native-fold.txt), [cube samples](cube.txt)
and [one twelve-switch path](path.txt).

These are warmed CPU measurements. Each entry is the median of
seven batches divided by calls per batch. Deno uses wall time.
Native OCaml uses process CPU time. Compare methods within a
runtime. The fold and spill harnesses rotate the first method
across batches. The cube runs methods in a fixed sequence.
All timings use the same cases repeatedly. No browser, graphics
device, network or renderer participates.

## Fold

Microseconds per line, including allocation and event ordering.
Input positions and cut arrays are already present. Each call
finds the ranks anew. The reported baselines use the same packed
output as the candidate traversals.

| Runtime and line | Events | Exhaustive | Range | Masks |
| --- | ---: | ---: | ---: | ---: |
| Deno attached | 17 | 118.933 | 2.711 | 8.794 |
| Deno detached | 12 | 113.680 | 2.701 | 8.796 |
| Deno touch | 206 | 20.616 | 2.643 | 3.627 |
| Deno zigzag | 97,792 | 416.646 | 1,126.773 | 1,220.424 |
| OCaml attached | 17 | 88.500 | 5.355 | 13.300 |
| OCaml detached | 12 | 87.254 | 5.276 | 13.316 |
| OCaml touch | 206 | 13.501 | 3.149 | 4.319 |
| OCaml zigzag | 97,792 | 557.984 | 972.531 | 1,177.125 |

The range search wins on both transported lines in both runtimes.
It also wins on the short touch case. When every segment crosses
every cut, the face-first scan avoids a large stable scatter.
At 16 bytes per event the zigzag alone returns 1,564,672 bytes.

The Deno cut array takes 1,528 bytes and 4.412 µs to build.
The additional mask table takes 4,608 bytes and 2.769 µs.
Packing the attached line takes 0.736 µs. Including conversion
from and back to public objects, range takes 3.465 µs against
619.820 µs for the original object traversal. Transport of the
points is outside both measurements.

## First spill

Microseconds per query in Deno. All variants allocate fresh
outputs. Capture runs the ordinary water from rest through
the first spill. The validation pass copies the transfer arrays
once and checks their shape and spending bounds.

| Task | Median µs |
| --- | ---: |
| Capture from rest | 75,796.000 |
| Validate and copy the capture | 2,757.875 |
| Scalar, full reverse | 1,338.258 |
| Scalar, sparse after preparation | 44.445 |
| Scalar, prepare and run sparse | 2,862.521 |
| Three separate outlet cells, full reverse | 3,987.260 |
| Three separate outlet cells, prepare once and run sparse | 2,905.323 |
| Series, dense after preparation | 14,869.438 |
| Series, reachable addresses after preparation | 219.943 |
| Series, reachable addresses and orders after preparation | 111.711 |
| Series, prepare and run masked | 2,768.604 |
| Full scalar query from rest | 75,940.042 |
| Sparse scalar query from rest including preparation | 78,066.000 |

Three separate readings amortize preparation in this capture.
One query from rest is still dominated by the water. The timings
are independent measurements and should not be subtracted to
estimate a stage.

The 16 sweep buffers occupy 7,077,888 bytes for faces and
exchanges, with another copy in the prepared history. A full
response occupies 294,912 bytes. The series returns 5,013,504
bytes in every method. Its dense traversal evaluates 5,603,328
address and order pairs in each direction of the calculation.
The masked traversal evaluates 3,885 vertical and 4,521 horizontal
pairs. Its final scratch arrays contain 896,136 bytes. This
excludes runtime objects, transient copies when rows grow and
allocator overhead. The [coefficient check](../../SPILL.md)
retains an independent exact calculation.

## Stretch cube

Native OCaml CPU time per ordered query in ns, including key
traversal and checksum. Each batch visits every word with an odd
stride, cycling to reach 2,097,152 queries. The build columns give
µs per table including allocation. Table bytes include the array
header and exclude the verification data and query stream.

| Decisions | Direct ns | Prefix ns | Full ns | Prefix build µs | Full build µs |
| --- | ---: | ---: | ---: | ---: | ---: |
| 8 | 18.99 | 13.92 | 1.64 | 0.054 | 2.232 |
| 16 | 76.24 | 24.37 | 1.92 | 0.724 | 563.938 |

At 16 decisions the prefix consumes 2,056 bytes against 524,296
for the full table. At 8 it consumes 136 against 2,056 bytes.
A very long stream from one fixed starting state favours full
lookup. The quick build and small footprint make prefixes worth
testing on shorter streams. No timing includes the cost of finding
a new physical model for the starting state.

## Reproduction

Follow the [run instructions](../../README.md#make-a-record).
The [manifest](manifest.json) describes the Deno files. The
[checksums](SHA256SUMS) cover all 68 files, including that
manifest and the native cube tables. Two runs on this host
produced identical buffer bytes. Retain the generated buffers
when taking this experiment to another machine.
