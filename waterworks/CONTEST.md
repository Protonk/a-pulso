# The same gesture in different water

**Can a change in the first wall tell us which equation to keep?**
Start each pool at rest. Give it the two strokes and motor
commands from [Impulse](README.md#remove-a-push). Let each hand and
hoop respond to its own water. Ask again at a finer water clock.

~~~sh
deno run waterworks/contest.js --subdivisions 4 --near-dose
cd waterworks
dune exec ./contest.exe -- --subdivisions 4 --near-dose
dune exec ./contest.exe -- --layers 8 --subdivisions 4 --near-dose
dune exec ./contest.exe -- --layers 8 --subdivisions 4 --near-dose --refit
~~~

## Hold the contact dates

Use the 192 × 96 grid with Freeboard's worn tile, 1.12 m of water
and a 1.46 m rim. Run 180 contact ticks at 120 Hz to reach 1.50 s.
Number ticks from zero. Drive the hoop from tick 60 and free it at
90. Each tick the hoop acts before the hand. Put dye in before
either. In this [live motion experiment](contest.js) the work can
change even when the commands agree.

* `--skip` leaves out the first hand push of the second stroke at
  tick 84 and rejoins the scheduled path on tick 85.
* `--detach` ends hoop contact before it acts at tick 84. Its last
  speed then stays on the instrument. Either change can run alone.
* `--subdivisions N` requests N water intervals between contacts.
  The default is 2. Each solver can subdivide further for stability.
  The split pools alternate their sweep order on the water clock.
* `--ticks N` ends before contact N. The first spill date is the
  end of the first accepted water step with a discharge. Keep
  **all** faces on that step. Far, right, near and left start at
  addresses 0, 192, 288 and 480 respectively.

For the OCaml basin, `--paired` shares each odd-mode decay factor
between the two velocities in the same column after discharge.
The default still computes them separately. `--check-paired` drives
both versions with the same ordered impacts. It checks the bytes
offered to the contact worker, each accepted step report, the order
and amounts of all exits and each depth, slab velocity and dye mass.
On the first spill it also replays the step from two copies of the
entering state at the same remaining time. It compares the pre-spill
depths and every donor piece in remap order.

Run `--profile` on either single version for elapsed seconds in the
water step, contacts and observers. Contacts include preparation of
the fields, the worker round trip and application of the impacts.
Observers include the per-step inventories and conservation checks.
The [live recorder](performance/live.sh) measures the entire process
as well, including the worker starting and stopping. It runs the
bitwise comparison separately before measuring either path.

The [OCaml basin](contest.ml) sends its current depth, two mean
momenta and two half differences to the JavaScript controls.
They return every addition to momentum in order, including repeated
visits to a cell. Each slab in one half gets the same velocity
increment. The change in kinetic energy of the touched slabs checks
cumulative work each tick. Water and dye including all exits must
balance after each accepted step.

With two slabs the worker also runs an independent
[JointSlabs](joint.js) trial from rest. Check the readings, the
first face set, water lost at each of the 576 faces, all five water
fields and both dye fields at the end. The ordinary split solver
has a separate row. Its 120 Hz trial spills 2.810514 L.

## Which wall goes first?

The entries give **first faces** and total **litres** lost by
1.50 s. Use 2, 4 and 8 subdivisions. Refit rebuilds both velocity
profiles from the two half means using the first and third cosines
after every accepted water step. The dye rule stays fixed.

| Water | 240 Hz | 480 Hz | 960 Hz |
| --- | ---: | ---: | ---: |
| Pool | 260 / 1.57570 | 460 / 1.13680 | 460 / 0.96094 |
| Slabs | 459–461 / 1.37772 | 460 / 0.97780 | 460,476 / 0.81857 |
| JointSlabs, two layers | 259 / 1.40219 | 460 / 0.99252 | 460 / 0.82491 |
| JointPool | 259 / 1.60685 | 460 / 1.15581 | 460 / 0.96942 |
| FittedPool | 259 / 1.92408 | 460 / 1.41664 | 460 / 1.20273 |
| CornerPool | 259 / 1.92355 | 460 / 1.41620 | 460 / 1.20235 |
| Basin, eight layers | 460 / 0.43306 | 460 / 0.24951 | 473,474 / 0.18207 |
| Basin, eight, refit | 259 / 1.77349 | 460 / 1.36446 | 460 / 1.16913 |

At 240 Hz the two-layer joint run takes 434 steps. The eight-layer
runs take 448 and 504. At 480 Hz all take 720. At 960 Hz all take
1,440. At the two finer clocks the first **wall** no longer
distinguishes keeping eight layers from refitting. Changing the
clock also changes how often the fit acts.

**Had anything spilled before the edit?** Stop the eight-layer
comparisons with `--ticks 84`. At 480 Hz the refit spills 0.05163 mL
by then, starting at 0.695833 s. At 960 Hz it is still dry, first
spilling at 0.706250 s in the longer run. Keeping all layers leaves
the rim dry at the cut on both clocks.

At 480 Hz the unedited spill for 2, 4, 8 and 16 layers is
0.99252, 0.47094, 0.24951 and 0.19660 L. Skipping one push
**increases** the eight-layer spill to 0.35753 L. Detaching the
hoop alone gives 0.25058 L. With the ordinary pool those same
commands need their own responsive runs. Skipping increases the
ordinary spill from 1.13680 to 1.35574 L on this clock.

## Move the bottle, then change the outlet

The default dose is 1 mg in an upper disk of radius 6 cm at
(9.82, 3.20) m on tick 84. At 480 Hz JointSlabs carries about
$10^{-42}$ µg out. Treat that tiny trace as a numerical reading.
Try two other 1 mg doses on tick 72, each with a radius of 1 cm.
Use `--rim-dose` for the centre of cell (191, 67) at right face
259 or `--near-dose` for (172, 95) at near face 460. The dose
stays fixed even if the spill moves. At 480 Hz JointSlabs recovers
about $3.3\times10^{-22}$ µg for the right dose and 1.3273 µg for
the near one. Moving the bottle leaves its water and contacts
unchanged. All recoveries count **every** outlet.

With more slabs, [the outlet](outlet.ml) normally takes water
from the surface down. Try `--upper` to take equal amounts from
every upper slab. Both faces at a corner draw on the same stack.
The jet carries the withdrawn tangent and its own normal speed.
The remaining upper half shares the normal correction after
restoring equal widths. Both rules give the same two-layer update.

| Eight slabs, near dose, 480 Hz | Spill L | Out µg | In lower half µg | Refit energy per density |
| --- | ---: | ---: | ---: | ---: |
| Keep, surface | 0.249509 | 0.003953 | 273.704 | 0 |
| Keep, upper | 0.249503 | 0.003905 | 273.705 | 0 |
| Refit, surface | 1.364462 | 1.883920 | 381.314 | +0.523511 |
| Refit, upper | 1.363026 | 1.950685 | 381.741 | +0.523510 |

Switching the outlet moves the dye reading in opposite directions
in these two comparisons. At 960 Hz keeping eight slabs and skimming
the surface gives just 0.000428 µg out. The clock sensitivity still
exceeds the effect of the outlet in that comparison.

**Refitting does work.** With surface withdrawal at 480 Hz the
fit adds 0.523511 m⁵/s² per density while damping removes 0.826680.
The hand and hoop add 2.541509 and 1.758254 respectively. These
are signed contributions to kinetic energy. Transport, pressure
and discharge also act. This comparison cannot tell us how much of
the spill gap comes from losing vertical detail alone. All these
pools share hydrostatic pressure and one horizontal mesh. None
settles convergence.

## Change the order without paying for a fit

Start in clear water. Just before contact 72, swap the first two
horizontal velocity pairs within each half of every column, once.
In eight slabs these are 0 with 1 and 4 with 5. Apply the same near
dose in both runs. The intervention requires at least four slabs
and excludes refitting.

~~~sh
cd waterworks
dune exec ./contest.exe -- --layers 8 --subdivisions 4 --near-dose --ticks 84
dune exec ./contest.exe -- --layers 8 --subdivisions 4 --near-dose --ticks 84 --exchange
~~~

Repeat with 8 subdivisions, then omit `--ticks 84` for the full runs.
[Exchange](../examples/Water/Exchange.lean) proves equality of each
half's sum of any function of velocity at the swap. This includes
both momenta, all second moments and the work of adding a common
velocity increment within that half. The five fields sent to the
hand and hoop at the intervention match byte for byte. Products
accumulated with fused multiply-add can round differently. The
largest observed change among the second moments of each half and
whole column is $2.22\times10^{-16}$ m²/s².

| Water, eight slabs | Lower µg at 0.70 s | First faces | Spill L at 1.50 s | Lower µg at 1.50 s |
| --- | ---: | ---: | ---: | ---: |
| 480 Hz | 36.05238 | 460 | 0.249509 | 273.70429 |
| 480 Hz, exchange | 35.63202 | 460,472,473 | 0.246951 | 271.47722 |
| 960 Hz | 35.95996 | 473,474 | 0.182070 | 273.69416 |
| 960 Hz, exchange | 35.53606 | 473,474 | 0.179947 | 271.47070 |

At 0.70 s all four rims are dry. The difference in dye already
below the midpoint is about 0.42 µg at either clock. By 1.50 s
it is about 2.22 µg. Which face goes first gives a much less
consistent answer. These are consequences of a change in vertical
order on this grid. Damping, transport and later contacts can all
respond. The test leaves open which of them matters most.
