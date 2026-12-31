# Waterworks performance

**Which arithmetic can we avoid while keeping the same answer?**
The first [measurement record](records/2026-12-31-m5/) covers
three experiments and the cases where a faster traversal loses.
The player and its water equations are unchanged.

| Question | Calculation | Check |
| --- | --- | --- |
| Where does a folded line cross the grid? | [Range search and bit masks](fold.js) over 191 exact cuts | Compare every ordered event with [the exhaustive scan](../addresses.js) and [native OCaml](native_fold.ml). |
| How often did material change half before going over the rim? | [Finite transfer series](SPILL.md) on a fixed history | Check integer order masks, every coefficient against exact fractions, and scalar replay against [source.js](../source.js). |
| How many earlier decisions must change together before a reading moves? | [Boolean stretch cube](CUBE.md) with integer interfaces | Prove the threshold in [Lean](../../examples/Water/Cube.lean) and check all 65,536 sixteen-step histories by explicit splitting. |

The fold is a measurement of transported point samples. Only those
points have trajectories. The spill series describes a fixed release.
The cube prescribes how two cells stretch. Its order counts edits,
while the spill series counts changes of half. Neither order is a
time-step error estimate.

## Make a record

On a little-endian 64-bit Unix host with Deno 2, OCaml 5 and Dune 3,
run from the repository root. Pick a new directory each time.

~~~sh
sh waterworks/performance/record.sh /tmp/waterworks-first
~~~

[The recorder](record.sh) builds the native executables, creates
the binary cases, checks their answers and saves raw batch timings.
It refuses to reuse an existing directory. The Deno exporter has
write access only to the new buffers directory. The ordinary runs
use no network or browser. See [the porting guide](FORMAT.md)
for input layouts, numeric rules and output comparisons. To check
against the recorded host, run from the repository root.

~~~sh
sums="$PWD/waterworks/performance/records/2026-12-31-m5/SHA256SUMS"
(cd /tmp/waterworks-first/buffers && shasum -a 256 -c "$sums")
~~~

A changed file means the input or expected answer has changed.
Compare the actual buffers before attributing a discrepancy to a
new backend. Timing logs are meant to differ. The repository keeps
the generator, schema, digests, environment and readings. The
roughly 14 MiB of working buffers stay in the run directory.

### Record the second set

~~~sh
sh waterworks/performance/live.sh /tmp/waterworks-live
sh waterworks/performance/queries.sh /tmp/waterworks-queries
~~~

Run these one at a time. The [live trials](live.sh) take several
minutes. The recorder checks the 480 and 960 Hz trials through
180 contacts in lockstep before measuring the two implementations
in separate processes. Supply `480` or `960` after the directory to
repeat just one clock. The live checks include first-spill replays.
See [the contact protocol](../CONTEST.md#hold-the-contact-dates).

The [query recorder](queries.sh) includes the original binary cases,
the crossing sweep, a second release and a synthetic pass through
18,432 eight-slab columns. It saves checksums and raw batches.
Its [Deno replay](damping.js) reports numerical differences between
backends, including the first mismatching bits. Read that report
even on success. It deliberately keeps the measurements available
when another math library rounds differently.

## Run one experiment

~~~sh
deno run waterworks/performance/time.js fold
deno run waterworks/performance/time.js spill
deno run waterworks/performance/placement.js
deno run waterworks/performance/reuse.js
deno run waterworks/performance/path.js
deno test waterworks/performance
lake build Water.Cube
lake build Water.Damping
cd waterworks
dune exec ./performance/cube.exe -- --time
dune exec ./performance/native_fold.exe -- /tmp/waterworks-first/buffers --time
dune exec ./performance/native_fold.exe -- /tmp/waterworks-queries/buffers --sweep --time
dune exec ./performance/damping.exe
~~~

Fold timings begin with an intact sample line. The ordinary
object comparison includes conversion into and out of the packed
representation for the new methods. The native reader checks every
event before timing. The spill timings separate capture from reverse
queries and count validation and copying explicitly. The cube
times table construction separately from lookups.

## What to try next

1. **Give each crossing its final address.** Compare the current
   range traversal and stable scatter with a two-pass count and
   direct write. Use the exact cut intervals and handle a departure
   from a neutral run separately. Sweep from the attached line to
   the full zigzag. Keep both launch labels, face order and sign.
   Measure temporary bytes and the cost of the second pass.
2. **Reuse one history for many outlet questions.** Try a capture
   that transfers ownership of its arrays to the reader. Compare
   with today's checked copy. Time one cell, all three separately
   and a longer release with an earlier discharge. An unselected
   exit still changes what survives. Require the same scalar bits
   and the same supported orders before measuring repeated reads.
3. **Move one calculation inside the water step.** Both velocity
   components in [one column](../column.ml) use the same local
   clock and the same odd frequencies. Try forming each exponential
   once for both components while keeping the dot products and
   their order intact. Compare every slab and accepted duration on
   the [480 and 960 Hz live trials](../CONTEST.md), including the
   worn tile and the first spill. Then measure the whole run.

Keep integer addresses and exact geometric exclusions available
to every implementation. No averaging, quantization, tolerance
cutoff, or copying one location's water to its mirror for speed.
Report the cost of an unsuccessful experiment as carefully as a
successful one.
