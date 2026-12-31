# Waterworks performance

**Which arithmetic can we avoid while keeping the same answer?**
The first [measurement record](records/2026-12-31-m5/) covers
three experiments and the cases where a faster traversal loses.
The [second record](records/2026-12-31-m5-second/) follows the
cost of writing each crossing in order, reading one captured
history many ways, and sharing one damping calculation inside a
water column. It includes a numerical discrepancy between backends.
The player and its water equations are unchanged.

| Question | Calculation | Check |
| --- | --- | --- |
| Where does a folded line cross the grid? | [Range search and bit masks](fold.js) over 191 exact cuts | Compare every ordered event with [the exhaustive scan](../addresses.js) and [native OCaml](native_fold.ml). |
| How often did material change half before going over the rim? | [Finite transfer series](SPILL.md) on a fixed history | Check integer order masks, every coefficient against exact fractions, and scalar replay against [source.js](../source.js). |
| How many earlier decisions must change together before a reading moves? | [Boolean stretch cube](CUBE.md) with integer interfaces | Prove the threshold in [Lean](../../examples/Water/Cube.lean) and check all 65,536 sixteen-step histories by explicit splitting. |
| Which calculation can two velocities share? | [Odd-mode damping](../column.ml) on a single post-spill clock | [Prove the real identity](../../examples/Water/Damping.lean), [replay live contacts](live.sh) and [compare two math libraries](damping.js). |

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

Compare the roughly 43 MiB of buffers with the second record.

~~~sh
sums="$PWD/waterworks/performance/records/2026-12-31-m5-second/SHA256SUMS"
(cd /tmp/waterworks-queries/buffers && shasum -a 256 -c "$sums")
~~~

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

1. **Change the write stride by one record.** At 512 full passes
   a launch writes 191 events with an 8,192-byte stride between cuts.
   Try 509 through 515 passes at a common launch count. Then hold
   the line fixed and change the distance between cut buffers by
   one record. Include packing back to the ordered array. Keep the
   one-cut reversals and the actual transported lines as controls.
2. **Ask about thirteen exits in one walk.** At tick 84 put a bit
   for each selected outlet at an address. Use the union only to
   decide which independent calculations to visit. Keep a separate
   weight for each question and the same face order. Check against
   thirteen individual reads, including a fully spent donor's
   subtraction residue. Repeat with 26 outlets at tick 93. Measure
   the cost of building and storing the index, even for one query.
3. **Separate the factor from the loop.** Put two exponential calls
   into the same explicit two-component loop as the paired kernel.
   Compare that control with one call and the current separate
   transforms. Check equal bits before timing. Alternate which runs
   first at consecutive identical input steps, retain timing by step,
   then repeat the independent whole runs at both clocks. This will
   help distinguish allocation, arithmetic and run-to-run variation.

Keep integer addresses and exact geometric exclusions available
to every implementation. No averaging, quantization, tolerance
cutoff, or copying one location's water to its mirror for speed.
Report the cost of an unsuccessful experiment as carefully as a
successful one.
