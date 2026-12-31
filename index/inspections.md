# What the readers looked for

The readers found the intended passage four times in 36 attempts
using just their first heading. Once they could search the whole
index they found it all 36 times. **The first obstacle was often a
missing term.** Three different readers began with *mean velocity*.
Version zero put the calculation under *Pressure*.

## What we tried

We froze [version zero](https://github.com/Protonk/a-pulso/tree/e91fd82c8fdcda4059444ed2405471aaf08233e5/index)
with 1,306 printed locators, 186 headings and 28 redirects. Six fresh
GPT-6.3 Astra sessions worked independently, with no inherited
conversation. Three went from a question to the book. Three different
readers went from a passage without its address to the entry they
would expect and back to the book. All six had repository guidance
that already distinguished arrival from a global future and moving
tips from a drawn stroke. This limits what those two problems tell us.

Each reader received six cards, in the orders 123456, 456123 or
635241 within each direction. We kept the answer key and editorial
alternatives separate. Before exposing the index we saved one term
and a proposed distinction for each card. We then showed the matching
heading or its direct redirect, ignoring case. A missing heading
counted as a miss. We recorded one choice and an alternative if
available. Only then could the reader search all headings and entries,
choose again and read the selected steps to give evidence. The packet
exposed the printed wording as searchable text. The sittings tested
navigation by subject. Separate checks tested the typeset copy.

| Out of 18 per direction | Forward | Inverse |
| --- | ---: | ---: |
| First heading present directly | 4 | 6 |
| First term redirected | 0 | 3 |
| First term absent | 14 | 9 |
| First choice reached the intended step | 0 | 4 |
| First choice matched the keyed distinction | 0 | 0 |
| Whole index reached the intended step | 18 | 18 |
| Whole index matched the keyed distinction with evidence | 18 | 15 |

The [choice record](readings.psv) preserves order, first terms,
choices and runners-up by decision ID. A dash means no choice. The
second choice never replaces the first. The six problems repeat
across sessions of one model. The counts describe these sittings
only. There was no independent group starting with the whole index.

## The cards

The forward prompts below are paired with the passages used in the
other direction. The inverse cards omitted headings, section and
equation numbers, links and note markers.

1. **How can the mean velocity accelerate even with no uniform component in the applied force? I want the calculation for that special case.**
   The paragraph in §1.12.9 from allowing a uniform force through
   the case $h=0$. We keyed `problem-acceleration`. The general
   construction, the periodic part and the periodicity restriction
   were the alternatives.
2. **I can query every possible final kick. Which operation on that table tells me just whether the prescribed motion got there, whatever happens after release?**
   The arrival and miss cases and both identities in the §1.3.18
   note. We keyed `clocks-peak` against the zero kick, the constant
   test on its own and the late bound in §1.42.17.
3. **My encoding has already assigned a word to each history. Exactly when can someone reading those words meet a given error tolerance for every question?**
   The opening partition and diameter test in §1.6.2. The diameter
   must be at most twice the tolerance for each class and question.
   `clocks-diameter` competes with the midpoint construction and
   the next step’s obstruction for every width.
4. **For two runs with limiting velocities, which two probes suffice to check whether every limiting squared distance agrees?**
   The expansion around (92) in §1.39.3 and the paired equations.
   Try the runs’ own two traces. `terminal-distance` differs from
   the best shared error and the definition of the energy defect.
5. **How much is lost if I take the limit of each row’s work before adding up absolute values? I want the comparison of the two totals.**
   The passage from closed-prefix cancellation to finite sums in
   §1.42.4. Subtract $2A(t)+D$ from $2A(t)+2D$. We keyed
   `terminal-absolute` against the energy tails, the extra gain
   and the score at the endpoint itself.
6. **In the pool, which parts of a white stroke actually follow the water? Can I track its centre as a particle?**
   The passage in §2.8 from separate tip motion to joining the tips
   afresh. `terminal-tips` distinguishes this update from layer
   exchange and the escaped packets. A speck initially at the
   midpoint can part company with the new midpoint.

## Three different failures

**The key was too narrow.** All three inverse readers chose
`problem-cover` and gave `problem-acceleration` as runner-up. Their
excerpt supplied both the general affine pressure and the special
case with zero mean force. They correctly recovered the general mean
balance and identified the special case in their evidence. We kept
all three strict misses. For another sitting ask about the general
slope and the zero-force specialization on separate cards. The
[Clay comparison](clay.md) also caught a mistake in the old
[acceleration note](../docs/acceleration.md). The errata require
periodic pressure in the periodic problem.

**A right section can conceal a wrong distinction.** One search for
*arrival* reached the constant-one test at §1.3.18 and missed the
kick operation in the same note. The maximum over kicks detects
arrival. Positivity at zero also requires a global coast. Another
reader reached the equivalent late inequality much later in the proof.
We added the kick operation under both *Attainment* and *Kick*.

**A plausible heading can lead to a source instead of the calculation.**
Two forward searches under *Work* chose the splitting result in §4.5.
The endpoint calculation had been under *Summation order*. It now
also appears under *Work*, *Cancellation*, *Energy defect* and
*Absolute convergence*. Other additions include *Squared distance*
and *Stroke*, with routes from *Distance*, *Tips* and *White stroke*.

## What survived the repairs

Run `python3 -B index/readings.py`. It recounts the saved choices and
checks the revised paths by decision and passage. Of the 36 first
terms, 35 now lead literally to a heading or redirect with a relevant
entry. The remaining plural *squared distances* reaches *Squared
distance* through the trace command’s singular fallback. This is a
mechanical replay. No reader tried the revised edition in these sittings.

We moved §1.13.8 to a new page in a temporary build. All 612 addresses
survived. Of those, 434 changed folio. The opening proof map updated
29 entries. Nine note origins and 23 exits moved, leaving the reviewed
claims unchanged. Both layouts passed readback of all 1,322 printed
locators and all 38 note routes. A teaching walk revisited the shared
word and returned to the edited kick without changing the proof order.

The damage tests exchange the links for §§1.6.2 and 1.6.3 on one
index leaf and the two kick captions at §1.3.18. One alteration
preserves the page and the other even preserves the note. The PDF
check rejects the first. The question about the maximum rejects
the second.

## Putting smooth to the test

We audited the [periodic conditions](clay.md) against the manuscript
and ran a smaller trial on a draft with 1,366 locators. Two fresh
readers worked independently with no inherited conversation. One
received two questions and the other received two passages without
addresses. We saved first terms before showing the matching headings,
then saved the first selections before allowing a search of the
whole index and a check against the chosen passages.

| Card | First term | First selection | Whole index | Intended decision |
| --- | --- | --- | --- | --- |
| Whose derivatives count at time zero in the periodic problem, and in which variables? | Initial data | Pass, with `problem-initial` closest | `smooth-clay-rule` | `smooth-clay` |
| Could each frequency take every time derivative while the motion fails that test at launch? | Fourier modes | Heading absent | `smooth-sum` | `smooth-sum` |
| From the choice of zero pressure mean to the equation with convection restored | Pressure | `smooth-periodic` | `smooth-periodic` | `smooth-periodic` |
| From the gain of one spatial order by the multiplier to the conclusion assuming arrival | Regularity | `smooth-series` | `smooth-pair` | `smooth-pair` |

All four searches of the whole index recovered the intended passage.
Three matched the keyed distinction. The first reader found the
Clay condition under **Clay problem**, supplied both fields and the
variables, and mentioned the keyed entry as an alternative. The
inverse reader’s first choice under **Regularity** was the estimate
just before the desired conclusion. Both entries lead to §1.28.3.

In the [repaired edition](https://github.com/Protonk/a-pulso/tree/16e6de9086e9df78044b93cfab8ca869820f2233/index)
we named the fields in the conclusion, spelled out *Fourier modes*
and added entries under **Initial data**, **Fourier rows** and
**Regularity**. [The replay](test_catalogue.py) checks all four first
terms against the corresponding passages and [questions](questions/smooth.psv).
It also swaps just the captions for the hypothesis on the force and
the conclusion about the pair. This preserves the heading, step and
link while failing the question. The replay tests the edited routes.
We did not ask the same readers to guess again.

At `16e6de9` the manuscript had 33 occurrences of *smooth* and four of
*smoothness* across 23 passage bodies. We excluded two occurrences
of *smoothed* and one of *smoother*. Four titles use the same stem.
The regular and reflowed copies both passed readback of all 1,369
locators, including the 37 under **Smoothness**.
