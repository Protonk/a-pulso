# Reading A pulso

Choose a short sequence. Each begins with what you need from earlier
in the paper. Keep the steps you have read. Try the question before
opening the next step. You can begin at the pool without reading the
proof.

| Sequence | Steps in order | What you will do |
| --- | --- | --- |
| [Two clocks](clocks.md) | 1.1.1–2 | Replay a force and interpret a missing photograph. |
| [A coast and its continuation](coasts.md) | 1.2.4–6 | Price two different interventions followed by an arbitrary common schedule. |
| [Fix two dates](dates.md) | 1.6.4–5 | Move an edit toward the finish and test what happens on arrival. |
| [A peak and a Fourier coefficient](peaks.md) | 1.9.6–8 | Use a bound on prefixes, then decide what a single coefficient tells you about the fluid. |
| [Two windows on a moving thread](windows.md) | 1.9.9–10, after the peak | Decide what two observers can deduce from equally long stretches of the thread. |
| [Half a movie and one height](history.md) | 1.9.11, then 1.10.1–7 | Change the earlier drive without changing the replay velocity. Choose what to measure to recover the particles. |
| [Two replies](centre.md) | 1.12.7–8 | Invent tests and change the order in which choices are made. |
| [A rise before the horizon](rise.md) | 1.13.7–9 | Restart at a date of your choice and count the rows needed for a rapid rise. |
| [Four still readings](contact.md) | 1.19.15–16 | Test the effect of a row that starts empty. |
| [What did the missing pair contribute?](removal.md) | 1.20.1–5 | Compare the effects of erasing a pair once and erasing several in succession. |
| [One date and many rows](interval.md) | 1.20.6–10 | Try to hide an appreciable part of the rise in rows with very little work. |
| [A disc at one date](disc.md) | 1.20.11–15 | Try a ray on the imaginary axis and change the size of the time step. |
| [A date with no accidental zeros](zeros.md) | 1.20.16–17 | Test what isolated zeros say about an interval. Let an observer see the tolerance before excluding rows. |
| [A supply of work before the visit](recent.md) | 1.20.18–20 | Locate work on one row and test what would let you shorten the window. |
| [The fourteenth card](ace.md) | 1.42.1–4 | Move a hole round a suit, score the same rows twice and try taking a limit in two orders. |
| [At the pool](pool.md) | 2.1–16 | Try a stroke, a hoop and a moving probe. Follow a wave to the rim, open a weir and take the outlet back to the pool. |

## Take one step

The exercise links open the [paper](../A-PULSO.pdf). On a shared
page, stop at the next numbered heading. Alternatively, from the
repository root with Python 3.9 or later, run one line at a time.

~~~sh
python3 paper/onboarding/step.py 1.1.1 --reading
python3 paper/onboarding/step.py 1.1.1 --question
python3 paper/onboarding/step.py 1.1.1 --hint
~~~

The reading contains the current [manuscript](../A-PULSO.md) passage
and any prerequisites supplied by the exercise. Without a flag the
command prints the reading and question together. Run
`python3 paper/onboarding/step.py --list` to find any numbered proof
step or pool experiment. A filename marks a prepared exercise.
The other steps are available as readings from the manuscript alone.
For any proof step, `--reading --plain` gives the manuscript alone.
On steps without an exercise `--probe` offers a general prompt.

In **Half a movie**, the first three steps move from a symmetry to
actual drives. The next three ask what happens when the instrument
loses count of turns. The two final steps concern precision and
placement. Try the placement question before opening §§1.10.8–9.

## Make a prediction at the pool

Use [Freeboard with toys](https://protonk.github.io/a-pulso/freeboard/?toys)
or have a partner run the console. The paper includes the measurements,
so a reading can also proceed without a browser. To leave time for
a prediction, split each reading in two.

~~~sh
python3 paper/onboarding/step.py 2.1 --pause
python3 paper/onboarding/step.py 2.1 --reveal
python3 paper/onboarding/step.py 2.1 --question
~~~

At the pause, say what you expect and which observation would change
your mind. Then make the measurement or read the rest. Give your
verdict on that prediction before opening the question. Continue with
§2.2 and §2.3 in the same session. Save the red bead sample before
releasing the hoop. In §2.4 start a new return stroke. The toys in
§§2.5–7 use separate pools. For §2.8 the host can replay the collision
with `node examples/freeboard/traces.mjs` after the prediction.

For §2.9 use [the sealed strip](https://protonk.github.io/a-pulso/freeboard/?strip).
Reset the wave between trials. Return to the console with toys
for §§2.10–16. The sealed strip takes dates in seconds. The open
strip takes sample numbers. Record the clock with each reading.

## After a first attempt

To compare two versions with 12, 14 or 16 fresh Luna readers, use
[the paired readings](comparison.md). For a wider selection of routes,
see [the workshop](workshop.md). The [worked answers](answers.md)
include hints, control experiments and ways to try a changed case.
The [further questions](further.md) go beyond the printed steps.
Their [solutions](solutions.md) are separate.

To check the arguments for [several changed kicks](Prices.lean),
[ninety-nine turns](NinetyNine.lean),
[two fixed tests](Centre.lean) and
[one threshold over all tests](../../APulso/UniformTests.lean), run

~~~sh
lake build APulso.Payoff
lake env lean -DwarningAsError=true paper/onboarding/Prices.lean

lake build APulso.ThreadTurns Mathlib.Analysis.Real.Pi.Bounds
lake env lean -DwarningAsError=true paper/onboarding/NinetyNine.lean

lake build APulso.UniformTests
lake env lean -DwarningAsError=true paper/onboarding/Centre.lean
~~~
