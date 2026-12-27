# Working with a proof step

Start with a coast, a peak, half a movie or two replies. Each begins
with the facts needed from earlier in the paper. Keep the steps you
have read. After each one, try the questions before opening the next.
Give the argument that licenses each inference, especially when a
hypothesis changes. After the peak sequence you can continue for
two more steps on the moving thread.

| Sequence | Steps in order | What you will do |
| --- | --- | --- |
| [A coast and its continuation](coasts.md) | 1.2.4, 1.2.5, 1.2.6 | Price two different interventions followed by an arbitrary common schedule. |
| [A peak and a Fourier coefficient](peaks.md) | 1.9.6, 1.9.7, 1.9.8 | Use a bound on prefixes, then decide what a single coefficient tells you about the fluid. |
| [Two windows on a moving thread](windows.md) | 1.9.9, 1.9.10 | Decide what two observers can deduce from equally long stretches of the thread. |
| [Half a movie and one height](history.md) | 1.9.11, then 1.10.1–7 | Change the earlier drive without changing the replay velocity. Choose what to measure to recover the particles. |
| [Two replies](centre.md) | 1.12.7 | Invent tests under a weaker promise. |

## Read one step at a time

The exercise links open the corresponding pages of the published
paper. When two steps share a page, stop at the next numbered heading
and try the questions. To see only the current step, run one of these
commands at the repository root with Python 3.9 or later.

```sh
python3 paper/onboarding/step.py 1.2.4
python3 paper/onboarding/step.py 1.9.6
python3 paper/onboarding/step.py 1.9.11
python3 paper/onboarding/step.py 1.12.7
```

Change the number to continue. For example, after §1.9.8 run
`python3 paper/onboarding/step.py 1.9.9`. Each command inserts the current
[manuscript](../A-PULSO.md) step between the prerequisite facts and
the questions. It prints only that step. Later steps assume the earlier
ones in the same sequence.

**Half a movie** goes from §1.9.11 directly to §1.10.1. The
first three questions move from a symmetry to actual drives.
The next three ask what happens when the instrument loses count
of turns. For a longer session, take the two final steps on
precision and placement. Try the placement question before
opening §§1.10.8–9.

Two exercises have checked solutions. After trying the question,
choose [ninety-nine turns](NinetyNine.lean) after §1.10.6 or
[two replies](Centre.lean) after §1.12.7. From the repository root run

```sh
lake build APulso.ThreadTurns Mathlib.Analysis.Real.Pi.Bounds
lake env lean -DwarningAsError=true paper/onboarding/NinetyNine.lean

lake build APulso.ForcedValue APulso.TestDistance
lake env lean -DwarningAsError=true paper/onboarding/Centre.lean
```

## A workshop for one person and Luna

Open a fresh Luna session without the repository or earlier conversation.
Run these commands yourself, one at a time.

```sh
python3 paper/onboarding/step.py 1.2.4 --reading
python3 paper/onboarding/step.py 1.2.4 --question
python3 paper/onboarding/step.py 1.2.4 --hint
```

1. Paste only the output of `--reading`. Ask “What can you do with
   this step? Where did you have to supply something?” Pause there.
2. Paste the output of `--question`. Save the first attempt. Keep
   `--hint` in reserve.
3. Pick one line you heard. Ask Luna “What licenses this step?” Or give
   another fresh reader the same passage and the line as a proposal
   that might be true. Ask them to prove it or find where it breaks.

Keep a small record. Write the step number, the exact line, what the
reader had seen and what happened on challenge. One sentence can be
enough. If two readings fit, try clearer wording with a fresh reader.
Would the same sentence help a reader you have never met? Try it
in the handout. If it supplies a mathematical idea in response to
this particular reader, record where the coaching began.

**One handoff.** After reading §1.12.7 and the changed promise, a
reader proposed “the endpoint-centered test”. We passed the proposal
to a fresh reader with the same material. The second reader pointed
out that it mattered *which* endpoint and chose one available before
the run. A useful next question was “What can you write down before
you send the tests?” We left the choice out of the question.

The [worked answers](answers.md) give a first hint for each step.
After a sequence, the [further questions](further.md) ask for new
arguments. Their [solutions](solutions.md) are separate from the
proof in the paper.
