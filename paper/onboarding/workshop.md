# A reading workshop with Luna

The question for the host is what a reader can **do** after a page.
Pick a claim that could be carried into a different problem. Keep
the reader's first attempt even if a later answer is better.

For the narrower [paired comparison](comparison.md) of the revised
readings, use the prepared stops there. Save the changed cases before
exchanging claims. The broader workshop below also allows discussion
between stops.

## Plan a pass through §1

Choose a single revision. From the repository root run

~~~sh
python3 -B paper/onboarding/step.py --check
python3 paper/onboarding/step.py --chunks 3
~~~

The first command uses the paper builder, Pandoc and Poppler to check
numbering, exercise links and prediction stops against the PDF. The
second lists the proof in manuscript order. Each step occurs once.
A group ends at the third step or a section boundary, whichever
comes first. The word counts include formulas. Split a dense group
or join two steps when a calculation needs both.

For a first pass, give two readers each of the ten routes below.
Run as many pairs at once as you can follow individually. Start a
new session with **no inherited conversation** for each reader.
Ask them to work with the excerpts alone, without files, search or
tools. Send only the next passage when the reader is ready. Keep
the same reader for the whole route. Close a pair's first attempts
before exchanging claims.

Each row gives the host a changed case to hold back. On Playback,
which has no prepared exercises, ask for the line that justifies
the first conclusion and any premise needed from earlier pages.
Supply a requested earlier passage separately and record its number.

| Route | Steps, in order | A change to try after the first argument |
| --- | --- | --- |
| Opening | §§1.1.1–2 | We can measure velocity at just one point. Can two fields agree there and give different fresh readings? Exhibit them. |
| Coast | §§1.2.4–6 | Allow a second kick to differ. After the [two-kick question](further.md#which-run-reached-the-kick), keep the third kick for an independent attempt. |
| Fixed dates | §§1.6.4–5 | The dates alternate between $H$ and $H/(n+2)$. Which widths admit exact answers? Which have a common accuracy obstruction? |
| Playback | §§1.11.1, 1.11.3–5 | Reverse the shear alone. Which of the outgoing signal and the first returning contribution changes sign? Trace the two factors. |
| Threshold | §§1.12.7–8 | After §1.12.7 pass on the [proposal about all coasts](further.md#can-the-threshold-depend-on-the-test). Save the first argument before the examples. If needed, [split the problem](comparison.md#run-a-pair). Try §1.12.8 unaided. |
| Rise | §§1.13.7–9 | Move the test to $H-2/N^2$. Can you still force a lower bound proportional to $N$? Choose the integer in the restart test. |
| Removal | §§1.20.1–5 | Before §1.20.2 compare $g_0+5g_2$ with $g_0+5g_2+ag_1$. Could the new coefficient hide the launch sign? |
| Timing | §§1.20.6–10 | Which observer can identify the launch, one who sees the initial rate of an outer vertical row or one who sees the entire horizontal shear? Give the launch data from §1.20.1. |
| Disc | §§1.20.11–15 | Restart at $t-R/2$ instead of $t-R$. How must you change the restrictions on $R$? Which parts of the proof still work? |
| Zeros | §§1.20.16–17 | A reader chooses the scales last, but each must lie below a known envelope chosen first. Does this change which tolerances work? |

These routes sample the proof. Keep a list of untouched ranges from
`--chunks` and a separate list of disputed inferences. On the next
pass include one of each. A reader who has seen the answer to a
neighbouring question can help test a transfer. Use a fresh reader
for a first encounter.

## A sitting

The host has the repository. If the session inherits project guidance,
record any overlap. The root guidance already distinguishes arrival
from switch-off. For example, prepare a private note for the first
stop, then send the next two outputs separately. Ask the reader
to name any assumption or earlier result they need before going
further. If you have just supplied that result, mark where it
entered the argument.

~~~sh
python3 paper/onboarding/step.py 1.13.7 --record rise-a
python3 paper/onboarding/step.py 1.13.7 --reading
python3 paper/onboarding/step.py 1.13.7 --probe
~~~

To read a connected passage in one sitting, use the same range on
both `--record` and `--reading`, e.g. `1.11.3 --through 1.11.4`.
The next heading stays hidden even on a shared PDF page. Keep later
steps back when they give away a question. To test the contribution
of the exercise introduction, add `--plain` to both commands for
one reader. Record which version each received.

1. Send `--reading`. Ask “Pick one line. What does it let you
   infer? Which part of that inference, if any, is left for you?”
   At the pool send `--pause` instead.
   Wait for the prediction and a proposed measurement. Then send
   `--reveal` and ask what the reader would keep or revise.
2. At a prepared stop, send `--probe` for the question. Elsewhere
   it supplies the opening prompt from step 1, so ask it just once.
   Hear the first argument in full. Where the reader
   wants a measurement, ask what result would settle the question.
   Run it or give the corresponding observation alone from the
   [worked answers](answers.md). Keep observations separate from
   explanations. Record any experiment you could not run.
3. Pick one line. Ask “What licenses this step?” If the reader is
   stuck, offer `--hint` where available and record when the help
   began. Let a reader pursue an unexpected construction.
4. After a change of premise or a new example, ask for a new
   argument without further help. Where did the earlier reasoning
   still work? Save one claim to pass to someone else.

## Exchange the claims

Give one reader in each pair the other reader's exact sentence as
a proposal to check. Leave its status open. If a proposed proof
fails, ask separately whether the conclusion fails. Ask the second
reader for a different example or an independent repair. Keep the
author's own revision distinct from the second reader's reasoning.

### What to listen for in the changed cases

Keep these notes with the host. An alternative argument can be as
informative as the one below.

* **Opening.** Translate a nonzero shear so that it vanishes at
  the sampling point. Compare it with rest using §1.1.2.
* **Fixed dates.** For each width the construction applies to
  the new interior date. The displayed accuracy is bounded below
  by $R^2 e^{-4H}/100000$. At the horizon the edited state is
  known exactly. There is no final interval left in which to
  complete the construction. On the alternating schedule every
  interior date still has a positive gap on both sides. Now replace
  the odd dates by $H-H/(n+2)$. If the reader says the gap closes,
  ask which gap. The time left tends to zero. The lower bound
  $2\varepsilon$ on the answer separation tends to $R^2/50000$.
* **Playback.** The outgoing coefficient rate contains one factor
  of $A$. Returning to $K$ uses the shear again, giving $A^2$.
* **Rise.** For large $N$ try the restart test with
  $\lfloor N/2\rfloor$. The guaranteed duration must cover $2/N^2$.
  To keep $N/32768$ as the low threshold with room to spare, take
  $\lfloor N/\sqrt2\rfloor\ge 2N/3$ for $N\ge25$. At $N=8$,
  compare $1/36<2/64\le1/25$. For $N\ge8$ the changed interval
  still has length at least $1/(4N)$, giving the same contradiction
  from energy loss if no low point exists. Count rows at the
  earlier derivative witness. There $m>CN/E(0)$ suffices.
* **Removal and timing.** The two outer gains add to $-600$
  in either launch. With weights $1,5$ the sums are $1400$ and
  $-6600$. Adding $ag_1$ subtracts $200a$ from both. Either outer
  gain alone distinguishes the launches.
  Even all the horizontal coefficients in §1.20.10 fail.
* **Disc.** The target is now $R/2$ units after the restart.
  Require $R/2<t$, $3R/2<T-t$ and $2R\le\eta^2$. The target only
  needs to lie inside the diameter.
* **Zeros.** Use the upper envelope itself for the scales.
  Decreasing any scale can only remove keys from $Z_\delta$.
  The date is still fixed.

### Where to pause again

* At the second kick, first hear the bound. Ask the reader to
  name each run whose failure they used. A right price can come
  from a comparison between the wrong runs.
* In the threshold problem, if a reader assumes a ball contains
  infinitely many endpoints, try the pairs $(2n,2n+1)$ on the real
  line. If they only checked the left endpoints, try $(n+1,0)$.
  Record which example you supplied.
* At the pool, write down the requested time before giving the
  reading. If someone asks for a speed “at release”, take them
  literally. What would it take to observe motion?

### A separate route through the pool

For §§2.1–18 follow the [prediction stops](README.md#make-a-prediction-at-the-pool).
Keep the initial surface speed and the depth. Could both contributions
shrink while the magnitude of their sum grows? Ask for a profile.
For the two taps, ask when the prediction first applies and what
happens by the end of the tick. For the current, compare two meanings
of arrival. For the probe, ask who chooses the sign and how often. For the white
stroke, record a prediction before giving the three displacements.
Save the verdict before asking about the two tolerances. Keep
coordinates in the pool separate from screen pixels.

Run the controls for §§2.1–16 in the [lab edition](../README.md#older-calculations).
At the strip, save both predictions before pressing either button.
For the rim, ask which readings could establish a first encounter.
Once the weir opens, keep separate columns for discharge now and
volume so far. Ask how soon a return could change the reading.
In §2.14 let the reader change the number of stations with the
clock fixed before changing the clock. In §2.15 ask for both
signs before giving either sum. Back at the corner, ask which
pairs of runs change just one thing.

### Across the two sections

Let an opening reader see the pool and a pool reader see the opening.
Send the new steps in order. Then ask both readers the same question.

> In §1.1.1 we have a photograph of the velocity at switch-off.
> In §2.3 we have the initial surface speed. What does each record
> fix about the future? What is left to find out?

Keep the first answers. Then change the problem.

> Two runs reach $H$ with identical velocity fields. We know the
> equations but cannot compute $G$. Could the maximal unforced
> lifetimes differ? The velocities during the coasts? The two
> discounted readings $Q(H)$? Give the reason for each answer.

> Now match the depth and both layer averages of two isolated
> Freeboard columns. What can differ after two seconds? What if
> the initial curves can be arbitrary profiles with those averages?

Listen for a distinction between determining an outcome and being
able to calculate it. Uniqueness fixes the unforced future. Earlier
action can affect $Q(H)$. At fixed depth Freeboard uses a particular
curve fitted to two numbers. The pool measurement alone supplies
no lifetime theorem. Keep these later readings separate from first
encounters.

## What to bring back

Keep the `--record` notes locally. The revision and digest identify
the reading. Save the actual questions and any extra text you sent.
When comparing a pair, separate three moments.

* Before help, which inference could each reader justify?
* After a challenge, which step did they repair themselves?
* In the changed case, what could they now do without prompting?

If a reader never needed a particular idea, leave its status open.
A request for an omitted definition is evidence about the excerpt.
Once supplied, ask for the inference again and record the difference.

Group the notes by inference. Quote the strongest evidence on each
side, including a reader who succeeded where another stalled.
Distinguish a missing prerequisite, an unsupported inference, a
successful use after help, and an untested claim. Give a reader
credit for locating a real gap even when they cannot repair it.

For example, a reader predicted a backward turn from the red surface.
After seeing the printed result they pointed out that a forward turn
half a second later left the initial direction unsettled. They asked
for an earlier measurement. After receiving the first free tick and
the later reading, they declined to infer monotonicity in between.
The prediction was wrong. The distinction about timing survived a
change of experiment.

Compare the first arguments before comparing revisions. An idea
supplied by the host belongs in the record of help. A subsequent
unprompted use of it is new evidence. Preserve a well-founded
objection even if no reader resolves it.

Where readers stall at the same line, try **one** change with a
fresh reader. Restate a premise if it went missing, move the stop
if the page gave away the answer, or try a different question if the
first one admitted two readings. If an argument fails mathematically,
check it against the paper and library before editing the handout.
Bring back the passages, the reader evidence and the proposed edit.
A handful of sessions can identify repairs worth trying. It cannot
estimate how often all readers will need them.
