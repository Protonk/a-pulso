# Direct placement, repeated readings and paired damping

Measured on 31 December 2026 on Apple M5, macOS 26.7.1, arm64.
The [code](https://github.com/Protonk/a-pulso/commit/c86ef8e01a7ecfd69e7cb522542b6d1b1cc66bcc)
and [runtime versions](environment.txt) cover all three comparisons.
See [the recorder instructions](../../README.md#record-the-second-set)
and [the binary formats](../../FORMAT.md). The [file digests](SHA256SUMS)
cover 192 files. All 68 digests from the preceding record matched.
Reloading the later release from its manifest and binary arrays gave
byte-identical results for all 14 scalar readings and their masks.

Deno reports the median elapsed time per call over seven warmed
batches. Native fold and column timings use process CPU time.
Compare within a runtime. Programs allocate the returned records or
fields on each call. For the column benchmark both methods overwrite
separate work arrays, reset outside each sample. Live times include
the entire process and use seconds on the wall clock. These are CPU
experiments without a renderer.

## Where a crossing lands

[Placement timings](placement.txt) and [native timings](native.txt)
start with the positions of an intact line. Each full traversal
returns the same events in face and launch order. Both labels and
the sign are checked against the exhaustive answer. Count builds
the ranks and offsets. Emit reads an existing plan. Direct times
both passes together, with fresh output and cursor. The medians of
the two isolated passes need not add up to that of the full call.

Median microseconds per line, including the ordered output.

| Line | Events | Deno scan | Range | Direct | OCaml scan | Range | Direct |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Attached | 17 | 104.219 | 4.162 | 4.730 | 79.635 | 4.900 | 6.850 |
| Detached | 12 | 158.426 | 4.020 | 4.706 | 78.902 | 4.765 | 6.665 |
| Touch | 206 | 15.665 | 2.323 | 1.540 | 12.174 | 2.865 | 2.731 |
| Two full passes | 382 | 114.797 | 6.987 | 4.915 | 88.250 | 8.567 | 7.235 |
| Narrow | 382 | 105.084 | 7.033 | 5.561 | 85.527 | 8.173 | 13.743 |
| Neutral | 382 | 109.292 | 6.974 | 5.842 | 85.191 | 7.926 | 15.846 |
| 64 full passes | 12,224 | 135.688 | 61.778 | 23.442 | 136.891 | 120.531 | 44.541 |
| 384 full passes | 73,344 | 303.516 | 357.566 | 128.667 | 406.250 | 669.281 | 226.992 |
| Zigzag | 97,792 | 360.133 | 945.635 | 677.250 | 508.938 | 886.344 | 551.781 |

**Event count alone picks the wrong traversal.** Keep the range
search for the two transported lines. The three 382-event controls
each use 513 positions and return 6,112 bytes. In OCaml, direct
placement wins on two full passes. Range wins when the same number
of crossings lie on one cut. Moving 130 samples exactly onto that
cut changes just 130 source labels. Deno favours direct in all three.

For the zigzag, the full scan wins again. Deno's isolated count
took 3.640 µs and emission took 677.859 µs. At 384 passes these
were 3.915 and 130.556 µs. A full zigzag advances from one cut's
event to the next with an 8,192-byte stride. A sweep around
512 passes could separate a stride effect from an effect of output
size. These timings alone cannot identify a cache mechanism.

For 513 launches, direct placement needs 1,026 bytes of ranks and
two 768-byte index buffers, including the write cursor. Range starts
with 512 bytes of event space and doubles it as needed. It also
uses 768 bytes of JS offsets or 1,536 bytes of native offsets.
At 512 crossings the JS scratch buffers at scatter occupy 8,960
bytes. At 513 they occupy 17,152. That single additional crossing
increases the returned array by 16 bytes. On the zigzag the
1,564,672-byte output is unavoidable. Range also holds a 2,097,152-byte
event buffer and has discarded another 2,096,640 bytes in earlier
capacities. These are array payloads. Discarded capacity counts cumulative
allocation. We did not measure resident memory.

## What another outlet costs

[The reader measurements](reuse.txt) compare the same fixed history
from tick 72 with the same wall. Private capture stores the fresh
signed fractions directly. Reading supplied records requires a checked
copy. The two readers then use the same arithmetic. Both checks compare
all scalar bits against the full reverse and all order masks against
an independent full-grid scan before timing. Selection by cell groups
any sends at that cell.

Median microseconds per scalar query or complete set. The single
cells are 12671 at tick 78 and 13055 at tick 84. Each set runs
the individual outlet questions separately.

| History already captured | 78 one | 78 three | 84 one | 84 thirteen |
| --- | ---: | ---: | ---: | ---: |
| Full reverse | 1,187.733 | 3,566.240 | 2,100.867 | 26,519.041 |
| Copy once, then sparse | 2,438.023 | 2,481.479 | 4,448.969 | 6,776.521 |
| Copy already prepared | 33.192 | 98.339 | 140.352 | 2,424.375 |
| Private capture already prepared | 32.082 | 98.310 | 138.845 | 2,386.070 |

**One question on someone else's capture still favours the full
reverse.** The copy repays its cost for a set of three or thirteen
outlets. Keeping ownership at capture avoids a second 7,077,888 or
12,386,304 bytes of face and exchange arrays during preparation.
The scalar response always returns 294,912 bytes.

| From rest, including water, ms | 78 one | 78 three | 84 one | 84 thirteen |
| --- | ---: | ---: | ---: | ---: |
| Checked copy | 70.294 | 70.621 | 81.252 | 84.532 |
| Private capture | 68.154 | 68.282 | 77.326 | 79.604 |

The full reverse from rest took 68.908 and 78.295 ms for the
single questions. Most of this elapsed time goes to the water.
On a prepared history the joint mask query took 49.166 µs at
tick 78 and 578.055 µs at tick 84. The independent full-grid
controls took 2,942.245 and 5,398.073 µs. That comparison changes
both the traversal and the representation of the orders.

Only the final sends are selected. Dropping all six earlier discharges
from the longer release changes 974 scalar weights and 807 order masks.
Address 13247 moves from 0.0007729785874588845 to 0.0007756108336577258.
[The controls](../../reader_control_test.js) also find a real path
whose scalar weight rounds to zero, and a signed residue with no path.

## What one column can share

[The real calculation](../../../../examples/Water/Damping.lean)
permits one exponential per odd frequency for the two velocities at
the same local time. At eight slabs and positive clocks this saves
147,456 exponential calls per water step. It leaves the basis, dot
products, term order, depth and damping rate at each column intact.

[Run A](columns-a.txt) and [run B](columns-b.txt) each time
the same synthetic columns at 480 Hz, alternating which implementation
goes first. At eight slabs separate and paired took 270.24 and
239.04 ns per column in A, then 284.94 and 254.34 ns in B. The
paired version took about 11% less time in isolation. It also
changes the temporary arrays and loop structure. This comparison
cannot attribute all of the difference to the exponential.

For the live tests we ran [the recorder](../../live.sh) once
[at 480 Hz](host-480.txt) and once [at 960 Hz](host-960.txt).
An edit while an earlier invocation was running interrupted its
logging. All live readings below come from complete reruns at
the linked revision. Each timed run starts a new worker after
the lockstep checks. Within a clock the order is separate,
paired, paired, separate. The logs report water step, contacts,
observers, and whole-process elapsed time separately.

| Clock | Whole separate, s | Whole paired, s | Step separate, s | Step paired, s |
| --- | ---: | ---: | ---: | ---: |
| [480 Hz](time-480.txt) | 21.74, 21.66 | 21.31, 21.42 | 19.445, 19.376 | 19.031, 19.108 |
| [960 Hz](time-960.txt) | 43.23, 43.01 | 42.60, 42.15 | 38.904, 38.718 | 38.238, 37.837 |

The paired runs took 1.5% less wall time at 480 Hz and 1.7% less
at 960 Hz, comparing the midpoint of each pair of times. Two runs
per path per clock give only a small sample. Keep the separate
calculation as the default while testing the loop structure.

Both [480 Hz](check-480.txt) and [960 Hz](check-960.txt) passed
the bitwise test over 180 contacts, with the scuffed tile and the
same one-mg dose at tick 72. The first-spill replay compared all
18,432 depths before discharge and the ordered pieces of the remap.

| Water clock | Steps | First step with spill | First faces | Pieces on that step | Total L out |
| --- | ---: | ---: | --- | ---: | ---: |
| 480 Hz | 720 | 352 | 460 | 263,417 | 0.249508670 |
| 960 Hz | 1,440 | 707 | 473, 474 | 264,945 | 0.182070463 |

Changing the water clock still changes the spill. Within each clock
the implementation change preserved every checked reading.

## A separate test for a port

In [the clock probe](damping-check.txt) moving from 1.12 m to the
next larger binary64 depth changed the clock by three representable
steps. All eight factors rounded to the same values as before. The
10% change in mixing changed all eight. Never use one coincident
output to infer equality of the underlying clocks.

The [Deno replay](damping-deno.txt) reads the exact native basis,
inputs and clocks. Local exponentials differ in 290 of 147,456 factors.
The first difference is cell 111, mode index 7 (frequency 15).
OCaml returned `0x3feec7b7790e28b7`. Deno returned
`0x3feec7b7790e28b6`. That run differs from native in 725 entries of
the first velocity and 250 of the second. Replaying with the supplied
factors gives zero differing entries out of 294,912. This isolates the
exponential on these inputs and builds. A future backend can test
the transform and the exponential separately before trying a live run.
