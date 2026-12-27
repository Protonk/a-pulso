# Working with a proof step

Start with a coast, a peak, half a movie or the centre test. Each begins with the
facts needed from earlier in the paper. Keep the steps you have read. After
each one, try the questions before opening the next. Give the argument
that licenses each inference, especially when a hypothesis changes.
After the peak sequence you can continue for two more steps on the
moving thread.

| Sequence | Steps in order | What you will do |
| --- | --- | --- |
| [A coast and its continuation](coasts.md) | 1.2.4, 1.2.5, 1.2.6 | Price two different interventions followed by an arbitrary common schedule. |
| [A peak and a Fourier coefficient](peaks.md) | 1.9.6, 1.9.7, 1.9.8 | Use a bound on prefixes, then decide what a single coefficient tells you about the fluid. |
| [Two windows on a moving thread](windows.md) | 1.9.9, 1.9.10 | Decide what two observers can deduce from equally long stretches of the thread. |
| [Half a movie and one height](history.md) | 1.9.11, then 1.10.1–7 | Change the earlier drive without changing the replay velocity. Choose what to measure to recover the particles. |
| [Choose the centre](centre.md) | 1.12.7 | Move the centre of a distance test and see what the two readings certify. |

## Read one step at a time

The exercise links open the corresponding pages of the published
paper. When two steps share a page, stop at the next numbered heading
and try the questions. To see only the current step, run one of these
commands at the repository root with Python 3.9 or later.

```sh
python3 paper/onboarding/step.py 1.2.4
python3 paper/onboarding/step.py 1.9.6
python3 paper/onboarding/step.py 1.9.11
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

After trying the ninety-nine turns question, check the [Lean
solution](NinetyNine.lean) from the repository root.

```sh
lake build APulso.ThreadTurns Mathlib.Analysis.Real.Pi.Bounds
lake env lean -DwarningAsError=true paper/onboarding/NinetyNine.lean
```

## When working with a reader

For a short workshop, give a fresh reader just the first command.
Ask them to reconstruct the proof in their own words. Then give the
second command. Keep the third for when they ask for a hint.

```sh
python3 paper/onboarding/step.py 1.2.4 --reading
python3 paper/onboarding/step.py 1.2.4 --question
python3 paper/onboarding/step.py 1.2.4 --hint
```

Keep the reader’s first attempt. Change one hypothesis and ask which
line they would repair. Ask the reader to mark the exact line
where they needed another fact. If the wording permits two readings,
clarify the question before offering a mathematical hint.

The [worked answers](answers.md) give a first hint for each step.
After a sequence, the [further questions](further.md) ask for new
arguments. Their [solutions](solutions.md) are separate from the
proof in the paper.
