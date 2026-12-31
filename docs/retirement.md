# A smaller working repository

**Proposal.** Maintain the paper and its checks, the ordinary Freeboard
pool and a headless Waterworks. Keep the fourteenth card for §1.42.
Retire the extra players and old experimental controls in stages. A
retained experiment should answer a current question, reproduce a
published claim or catch a regression in a supported surface.
The trials below used temporary copies. No feature has been withdrawn.

## What a new maintainer should see

Open the root README with the live question, what the proof establishes
and the remaining gap. Follow with one short table giving each entry
point, its cheapest check and what a push publishes. Link that table from
AGENTS. Keep one current question and the next test in each area’s guide.
For instance, lead a reader from an attained interval to §1.28.3 with
`python3 -B paper/addresses.py --lean which-derivatives-belong-to-coast`.
Leave reaching every horizon visible as an open question.

| Area | Keep at these paths |
| --- | --- |
| Paper | `paper/` for manuscript, PDF, proof guide and teaching routes. Keep `APulso.lean`, `APulso/`, `index/`, `connections/` and cited `docs/` paths stable. |
| Freeboard | `site/` for public files, `examples/freeboard/` for the remaining player checks. Keep the full pool and embedded figure on the same implementation. |
| Waterworks | `waterworks/` for experiments, OCaml and controls. Keep `waterworks/performance/records/` with the backend comparisons. Leave shared browser modules at their existing imports. |
| Lean examples | Keep `RestoreShear`, `Freeboard`, `Water`, `Water/` and `EmitWater` in `examples/`. Of 44 Lean files, 35 enter the paper checks or emitter and eight others support Waterworks. |

Move the standing paper instructions into `paper/` and repair the deep
link in AGENTS. Fold live methods from FREEBOARD-PLAN and WATERWORKS-PLAN
into the Waterworks guide and topic notes. Retire the two logs and this
plan once applied. Fix the root, BASIN, site and guide links together.
Keep one source for each fact. The guide should point to the theorem,
the experiment or the publication workflow that supplies it. Avoid a
second checklist for relief to keep in sync.

## 1. Preserve the old edition and shorten publication

Use [the complete lab at 30e34ed](https://github.com/Protonk/a-pulso/tree/30e34edad0f247e38972788f395aca36faa3fea9)
as the reproduction route. Keep earlier pinned citations as written.
From a full clone, open the old edition in a separate directory.

~~~sh
git worktree add --detach ../a-pulso-lab 30e34edad0f247e38972788f395aca36faa3fea9
cd ../a-pulso-lab
node examples/freeboard/traces.mjs
python3 -m http.server 8000 --bind 127.0.0.1 --directory site
~~~

Visit `/freeboard/?toys`, `/freeboard/?strip` or `/waterworks/` on that
server. Verify all three before retiring their public versions. Put the
recipe in §3 and the guide. One copy in Git history suffices.

Pages currently runs 31 Node and two Python examples under
`examples/freeboard/` even for a PDF edit. Keep same-revision PDF
publication and a small player check. First run retained numerical
and film checks on changes to their dependencies, including shared
site modules. Then remove them from PDF-only publication. Check a
paper-only push and a solver-only push separately. The latter should
run the comparisons even if the site did not change.

## 2. Cut the optional controls and Impulse player

* Remove `bends`, `bends-screen`, `exterior`, `fifth`, `matched`, `paired`,
  `spill` and `touch` from `site/freeboard/`. Drop the six same-name scripts
  and `expiry.mjs` from `examples/freeboard/`. Edit the import map and
  versions, toy exports, Bends and watchSpill hooks, browser assertions,
  workflow and guides together. Keep snapshot preview. The Lean results
  in `Water.Fifth` and `Water.Spill` still support the paper.
* Remove `bottle.js`, `history.css`, `history.js`, `impulse.css`, `picture.js`,
  `player.js` and `projector.js` under `site/waterworks/`. Replace the player
  in `index.html` with the old edition instructions. Repair home, README,
  CONTEST and DEFORMATION links. Keep `edit.js`, `record.js`, `replay.js`,
  `dose.js`, `dye.js`, `transfers.js` and the separate `waterworks/bottle.js`.
  Film edits, comparison runs and dye transport remain testable.
  Link to the existing headless tests and old player from the replacement
  page. A new command-line player would bring back the maintenance cost.

These 23 files contain 3,405 lines before replacements and hook edits.
Ship each bullet in a separate commit that leaves a working site.
Keep the 14 ordered fingerprint inputs in `waterworks/worker.js` intact.
That includes `dose.js`, `dye.js` and `transfers.js` under the player
directory. Even rewriting a wrapper can invalidate a saved release.
Compare old plain and dyed recordings through a pending gate before
merging. If a later solver change requires a different fingerprint,
keep the revision refusal and point the reader to the matching edition.

## 3. Retire the console workshop and historical reproductions

Move the ten Node commands in §§2.8 and 3 to the old edition. Update
the nine public toy links, one local toy address and the strip link,
including the corresponding onboarding, answers and index entries.
Keep the prediction exercises reproducible. Serve an explicit route
to the old edition at `?toys`, `?experiment`, `?dev` and `?strip`.
Remove the debug paths in `play.js`, workshop, strip screen, unused
modules, import map entries and obsolete help links. Keep the numerical
`strip.js` used by `stress.js`. Preserve small direct checks for contact,
spill, layers, hoop and tracer motion before dropping the old scripts.

## 4. Remove the old calculations from the live tree

Retire the 49 top-level Python, JSON, C and Markdown example files
(5,860 lines at the reference revision).
First pin the guides and commands for the 26 used only by notes, then
the 23 in the paper guide’s dependency tree, including numerical inputs.
Preserve `Example.loop` and `Example.short_loop` in `APulso/LateKick.lean`,
then retire `ActionLoop.lean` and its Lake target. Update the replay line
and the action-loop note. Tell downstream clients to import `APulso.LateKick`
and use the original `APulso.Shear` wave names.

## Evidence and remaining checks

In scratch, deleting the workshop dependencies broke nine of ten paper
commands. Restoring the reduced toy exports and their dependencies passed
all ten. The proposed first cut passed 147 Waterworks tests including
the ten film tests, Dune, Deno formatting, type checks and lint. The worker with
only its fingerprint inputs reproduced plain and marked continuations
byte for byte, including a pending gate. An export of the old edition
reproduced the §2.8 midpoint gap of 0.02804 mm.

The browser fixture still called `bends` and `watchSpill` after the
numerical tests passed. Removing those checks and restoring pause and
resume around the retained tests let Chromium exercise the embedded
figure, reset, replay, cleanup and the replacement link. Both copies
opened the three console routes and the sealed strip under the
`/a-pulso/` base. The archived Impulse film advanced from tick 84 to 85.

Before each cut, test real browser input, reset, the embedded figure and
retired URLs under the Pages base path. Check for missing imports and
broken links. Run Lake, the Lean guide and emitter, Deno checks, film
tests and Dune. Rebuild the PDF, verify index destinations and run the
onboarding and Connections checks. The trials used local copies.
Verify the actual published routes and cached clients after deployment.
