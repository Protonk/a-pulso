# Working with a proof page

Choose either of the two sequences below. Each begins with the facts
needed from earlier in the paper. Keep the pages you have read. After
each one, try the questions before opening the next. Give the argument
that licenses each inference, especially when a hypothesis changes.

| Sequence | Steps in order | What you will do |
| --- | --- | --- |
| [A coast and its continuation](coasts.md) | 1.2.4, 1.2.5, 1.2.6 | Price two different interventions followed by an arbitrary common schedule. |
| [A peak and a Fourier coefficient](peaks.md) | 1.9.6, 1.9.7, 1.9.8 | Use a bound on prefixes, then decide what a single coefficient tells you about the fluid. |

## Read one step at a time

The links in the exercises open the corresponding pages of the published
paper. For a self-contained first passage, run either command at the
repository root with Python 3.9 or later.

```sh
python3 paper/onboarding/step.py 1.2.4
python3 paper/onboarding/step.py 1.9.6
```

Change the number to continue. Each command inserts the current
[manuscript](../A-PULSO.md) step between the prerequisite facts and
the questions. It prints only that step. Later steps assume the earlier
ones in the same sequence.

## When working with a reader

Share one passage at a time. Ask the reader to mark the exact line
where they needed another fact. If the wording permits two readings,
clarify the question before offering a mathematical hint.

The [worked answers](answers.md) give a first hint for each page.
After the three pages, the [further questions](further.md) ask for
new arguments. Their [solutions](solutions.md) are separate from
the proof in the paper.
