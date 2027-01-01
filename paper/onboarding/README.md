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
| [At the pool](pool.md) | 2.1–18 | Follow a wave to the rim. Compare a stroke with a ridge in Freeboard and remove a push in Waterworks. |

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

Start with [Freeboard](https://protonk.github.io/a-pulso/freeboard/)
in §2.17 or the [headless Waterworks trials](../../waterworks/) in
§2.18. The paper gives the measurements, so you can also read
without running either experiment. Split a reading in two.

~~~sh
python3 paper/onboarding/step.py 2.17 --pause
python3 paper/onboarding/step.py 2.17 --reveal
python3 paper/onboarding/step.py 2.17 --question
~~~

At the pause, say what you expect and which observation would change
your mind. Then measure or read the rest. Give your verdict before
opening the question. With Node 24 in the current checkout, check
the tracers and the edited film.

~~~sh
node examples/freeboard/traces.mjs
node --test waterworks/impulse_test.js
~~~

To repeat §§2.1–16, serve the [lab edition](../README.md#older-calculations).
Open [the local console pool](http://127.0.0.1:8000/freeboard/?toys)
and use the [original recipes](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/toys.md).
Keep the red bead sample from §2.2 for §2.3. In §2.4 start a new
return stroke. The toys in §§2.5–7 use separate pools. For §2.8
the host can replay the collision in the lab checkout with
`node examples/freeboard/traces.mjs` after the prediction.

For §2.9 use [the local sealed strip](http://127.0.0.1:8000/freeboard/?strip).
Reset the wave between trials. Return to the console for §§2.10–16.
The sealed strip takes dates in seconds. The open strip takes sample
numbers. Record the clock with each reading.

## Move one pulse earlier

Try this after §1.9. Start twice from rest with a particle at the
origin. At viscosity one apply the vertical force $b(t-d)\cos x\,e_z$.
The smooth pulse $b$ lies between zero and one and vanishes outside
$(0,1)$. Move its start from $d>0$ back to zero.

At $t=1+d$ both forces are off. If $b$ equals one on the middle half
of the interval, which particle is higher? Which is faster? Bound the
lead at any common time. What changes if you compare the particles
the same time after their respective releases?

<details>
<summary>Compare the two clocks</summary>

For the earlier start write $a$ for the speed at the particle and
$Z$ for its height on the cover. Extend both by zero before launch.
This shear has no self-advection. Its one spatial frequency gives
$a'+a=b$ and $Z'=a$. The later particle has height $Z(t-d)$.
At equal ages the heights agree. At a common time, $0\le a\le1$ gives

$$
0\le Z(t)-Z(t-d)=\int_{t-d}^t a(s)\,ds\le d.
$$

Once both pulses have ended, each particle's height plus speed
equals the same total impulse. The earlier particle leads by exactly
what it lacks in speed. For $t\ge 1+d$ this is

$$
Z(t)-Z(t-d)=e^{1+d-t}(1-e^{-d})a(1).
$$

The middle half ensures $a(1)>0$. The lead stays positive at every
finite time after release and tends to zero.

The [Lean exercise](MovePulse.lean) checks both arrivals and the
positive fresh reading at each endpoint. In `APulso.Workshop.Pulse`
follow `compare`, `lead_after`, `plateau_lead` and `lead_limit`.
From the repository root run

~~~sh
lake build APulso.EraseReturn APulso.DampedStep APulso.ForcedValue
lake env lean -DwarningAsError=true paper/onboarding/MovePulse.lean
~~~

</details>

### Stop halfway through the second pulse

Start at 0 and 1. Use the same smooth plateau in both runs. Now switch
both drives off at $H=3/2$. Predict the limiting difference in height.
What would you change in your prediction if we waited until $H=2$?

<details>
<summary>Account for the missing impulse</summary>

The quantity $Z+a$ has derivative $b$ during the earlier drive.
At switch-off we keep each particle's position and start the unforced
motion from the attained velocity. Each speed decays exponentially.
After $s$ units of coasting the earlier particle leads by

$$
\int_{1/2}^1 b(x)\,dx + e^{-s}\bigl(a(1/2)-a(3/2)\bigr).
$$

The integral is the impulse that the later drive never delivers.
Full strength from $1/2$ to $3/4$ and the unit bound give a limit
between $1/4$ and $1/2$. For the particular plateau in the
[exercise](MovePulse.lean), the values at $x$ and $7/4-x$ on the
last quarter add to one. The last quarter contributes $1/8$, so
the limiting lead is **$3/8$**. Waiting until 2 delivers both pulses
in full and restores the zero limit.

Follow `interrupt`, `interrupted_lead`, `interrupted_limit` and
`interrupted_exact`. At $3/2$ the later force jumps from full
strength to zero. Check the two smooth pieces on their own clocks.

</details>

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
