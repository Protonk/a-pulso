# Subject index

[Open the index](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=subject-index)
from the introduction or the PDF bookmarks. The alphabet across the top
of each leaf takes you to the first heading under a letter. The blue
section numbers take you to the individual steps, even offline. Follow
*See* for a different term and *See also* for another question.
The numbered entries under one heading follow manuscript order.

Try **Terminal tests**. The kick table has a maximum and a value
at zero. Both lead to [the same note](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-attainment).
Only one positive reading requires a global unforced future.
[Start from Clay’s conditions](clay.md) to ask which pressure belongs
in the periodic problem. The [inspection record](inspections.md) gives
the questions that sent readers to other headings.

Try **Smooth** next. The redirect to **Smoothness** gives separate
entries for Clay’s condition at zero, the hypothesis on the force
and the conclusion on an attained interval. The [shear in §1.28.3](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-which-derivatives-belong-to-coast)
is also accessible from **Fourier modes**. Why does differentiating
one mode at a time miss the difficulty at the initial date?

## Follow a claim in either direction

Run these commands from the repository root with Python 3.

~~~sh
python3 -B index/catalogue.py --trace Pressure
python3 -B index/catalogue.py --trace problem-acceleration
python3 -B index/catalogue.py --trace 1.12.9
python3 -B index/catalogue.py --trace return-to-laboratory
python3 -B paper/addresses.py --lean return-to-laboratory
~~~

The first trace follows a subject through the book. The second follows
one editorial decision. The third and fourth recover the decisions
at one step, including exclusions and incoming comparisons. The last
shows the formal statements listed beside that step. These inputs can
accompany a hand argument. The list alone establishes no dependency.

Exact permanent names take precedence. For example, `attainment` is
a passage and `Attainment` is a heading. Otherwise case is immaterial.
A failed heading search tries adding or removing a final s. A trace
will still show a broken quotation. Supply the [permanent name](../paper/steps.psv)
and the distinction that was wanted when reporting a mistake.

[Teaching walks](../paper/README.md#give-a-class-a-different-order)
can revisit a passage in any order. The section numbers in the book
and the proof guide describe the current edition. Changing the
pagination alone requires no edits to the map. Renaming, splitting
or renumbering a claim still calls for checking its prose references,
guide and exercises.

## Review an edit

The unit of review is a passage between consecutive numbered headings.
The 616 addresses include 42 headings that only group other passages.
Every passage with text has at least one printed entry. This includes
all 543 proof steps and 18 Freeboard and Waterworks readings.

* A [cell](cells/) gives a decision ID, passage ID, heading, distinction
  and literal fragment. The fragment must occur once within the body
  after folding whitespace. A leading exclamation mark records an
  exclusion. The apparent singularity of a change of variable in
  §1.12.2 is one reason to exclude **Blowup time**.
* A [link](links/) has two decision IDs, a relation, a print choice
  and a reason. The index prints each chosen pair of headings once.
  [Redirects](see.psv) lead straight to a populated heading.
* A [question](questions/) gives a heading, a problem, an intended
  decision, its closest alternatives and words that must select that
  distinction alone. A rival can occupy the same step or the same note.
* The [review record](reviewed.psv) keeps separate fingerprints for
  the passage and the decisions. It identifies referenced sections by
  name. Changing a reason reopens both ends of the link. Changing a
  question reopens the answer and every rival. These checks flag edits.
  Reading the mathematics is how we decide whether an entry is true.

**Pressure** and **Smoothness** have an additional check. Each occurrence
of *pressure* or *pressures* and each word beginning with *smooth* in
the manuscript body must have exactly one decision under its audited
heading. The check counts positions within a passage, ignoring case
when searching. Truncating *smoothness* to *smooth* in an anchor fails.
A heading containing the term needs evidence in the body of that same
passage. For example, *heat-smoothed* describes an operation. Its
[exclusion](cells/smooth.psv) keeps it out of the list of regularity
claims. Try `python3 -B index/catalogue.py --trace integrate-smoothed-product`.

~~~sh
python3 -B index/catalogue.py --draft
python3 -B index/catalogue.py --review return-to-laboratory
python3 -B index/catalogue.py
python3 -B index/test_catalogue.py
python3 -B index/readings.py
~~~

The draft check runs before review. Inspect a changed passage and each
decision affecting it. The review command prints candidate lines for
the passages you name. Replace only the reviewed lines, in ID order.
The ordinary check and the [paper build](../paper/README.md#rebuild-the-reading-copy)
require the record to agree.

## Check the reading copy

~~~sh
python3 -B paper/build.py
python3 -B index/verify_pdf.py
python3 -B index/test_pdf.py
python3 -B index/reflow.py
python3 -B paper/onboarding/step.py --check
python3 -B connections/check.py
~~~

The three index PDF checks additionally use `pypdf` (tested with 6.10).
They read the printed columns and link rectangles, check the named
targets against the headings, then try a damaged copy in a temporary
directory. The reflow trial builds another copy there, moving a step
onto its own leaf. Give the command a different shared step by ID or
number to try a different break. The last command also checks the
[Rocq proofs](../connections/).
For the first attempts of the six workshop readers and the changes they
prompted see [the inspections](inspections.md).
