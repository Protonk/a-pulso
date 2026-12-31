"""Regressions for passage identity, editorial evidence and selective review."""

from dataclasses import replace
import unittest

if __package__:
    from .catalogue import Index, addresses
else:
    from catalogue import Index, addresses


def reopened(before, after):
    return {key for key, _, _ in set(before) ^ set(after)}


class Catalogue(unittest.TestCase):
    def setUp(self):
        self.index = Index()

    def check_swapped_captions(self, first, second):
        self.index.check()
        a, b = self.index.cells[first], self.index.cells[second]
        self.assertEqual((a.key, a.heading), (b.key, b.heading))
        # Exchange just the captions. Both locators still lead to the right step.
        entries = self.index.heads[a.heading]
        for cell, other in ((a, b), (b, a)):
            changed = replace(cell, sense=other.sense)
            entries[entries.index(cell)] = self.index.cells[cell.id] = changed
        with self.assertRaisesRegex(ValueError, f"expected {first} alone.*{second}"):
            self.index.check_questions()

    def test_wrong_caption_in_the_same_step(self):
        self.check_swapped_captions("clocks-peak", "problem-zero")

    def test_smooth_force_and_smooth_pair_in_the_same_step(self):
        self.check_swapped_captions("smooth-pair", "smooth-input")

    def test_first_headings_for_smoothness(self):
        for term, answer, original in [
            ("Initial data", "smooth-datum", "smooth-clay"),
            ("Fourier modes", "smooth-modes", "smooth-sum"),
            ("Pressure", "smooth-periodic", "smooth-periodic"),
            ("Regularity", "smooth-result", "smooth-pair"),
        ]:
            with self.subTest(term=term):
                self.assertIn(term, self.index.names)
                head = self.index.alias.get(term, term)
                cell = self.index.cells[answer]
                self.assertIn(cell, self.index.heads[head])
                self.assertEqual(cell.key, self.index.cells[original].key)
                self.assertTrue(any(q[0] == head and q[2] == answer
                                    for _, q in self.index.questions))

    def test_anchor_must_occur_once_in_the_body(self):
        cell = self.index.cells["clocks-peak"]
        step = self.index.steps[cell.key]
        body = " ".join(step.text.split())
        for count in (0, 2):
            with self.subTest(count=count):
                text = body.replace(cell.fragment, cell.fragment * count)
                self.index.steps[cell.key] = replace(step, text=text)
                with self.assertRaisesRegex(ValueError, "anchor of clocks-peak"):
                    self.index.check()

    def test_unreviewed_plural_even_in_a_covered_passage(self):
        step = self.index.steps[self.index.cells["problem-gradient"].key]
        self.index.steps[step.key] = replace(step, text=step.text + " The pressures balance.")
        with self.assertRaisesRegex(ValueError, "review pressure"):
            self.index.check()

    def test_new_smoothness_claim_in_a_covered_passage(self):
        step = self.index.steps[self.index.cells["smooth-pair"].key]
        for word in ("Smoothness", "smoothing", "SMOOTH"):
            with self.subTest(word=word):
                self.index.steps[step.key] = replace(step, text=step.text + f" {word}.")
                with self.assertRaisesRegex(ValueError, "review smoothness"):
                    self.index.check()

    def test_partial_word_cannot_stand_for_a_claim(self):
        cell = self.index.cells["smooth-clay"]
        self.index.cells[cell.id] = replace(cell, fragment="requires joint smooth")
        with self.assertRaisesRegex(ValueError, "review smoothness"):
            self.index.check()

    def test_same_occurrence_cannot_count_twice(self):
        cell = self.index.cells["smooth-clay"]
        self.index.cells["extra"] = replace(cell, id="extra", sense="at launch",
                                             fragment="joint smoothness of velocity")
        with self.assertRaisesRegex(ValueError, "double count for Smoothness"):
            self.index.check()

    def test_smooth_title_needs_evidence_in_the_body(self):
        step = self.index.steps["attainment"]
        self.index.steps[step.key] = replace(step, title="A smooth arrival")
        with self.assertRaisesRegex(ValueError, "review smoothness titles"):
            self.index.check()

    def test_question_reopens_target_and_both_rivals_only(self):
        before = list(self.index.reviews())
        row = next(q for _, q in self.index.questions if q[2] == "transfers-no-help")
        row[1] = "Can the slope rise without direct help from a donor?"
        ids = ["transfers-no-help", "transfers-rising", "transfers-conditional"]
        self.assertEqual(reopened(before, self.index.reviews()),
                         {self.index.cells[i].key for i in ids})

    def test_link_reason_reopens_both_ends_only(self):
        before = list(self.index.reviews())
        a, b = "transfers-donor", "transfers-relay"
        row = next(r for _, r in self.index.links if r[0] == a and r[2] == b)
        row[4] = "A balanced helper can shrink by diffusion."
        self.assertEqual(reopened(before, self.index.reviews()),
                         {self.index.cells[i].key for i in (a, b)})

    def test_renumbering_preserves_reviews_and_named_destination(self):
        step = self.index.steps["attainment"]
        source = addresses.SOURCE.read_text()
        number = "900.2.3"
        moved = source.replace(f"{step.number}. {step.title}", f"{number}. {step.title}")
        moved = moved.replace(f"§{step.number}", f"§{number}")
        book = addresses.read(moved)
        self.assertEqual(book[number].url, step.url)
        before = list(self.index.reviews())
        self.assertEqual(list(Index(book).reviews()), before)
        book[number] = replace(book[number], text=book[number].text + " A new premise.")
        self.assertEqual(reopened(before, Index(book).reviews()), {step.key})

    def test_retargeted_reference_changes_the_review(self):
        steps = self.index.steps
        step = steps["matched-threshold"]
        old = steps["attainment"]
        new = steps["trace-tests"]
        before = list(self.index.reviews())
        text = step.text.replace(f"§{old.number}", f"§{new.number}")
        steps[step.key] = replace(step, text=text)
        self.assertEqual(reopened(before, self.index.reviews()), {step.key})

    def test_walk_keeps_revisits_and_accepts_note_names(self):
        book = self.index.book
        start = self.index.steps["attainment"]
        stops = [f"§{start.number}", "matched_peak", "attainment", "switch_off"]
        self.assertEqual(list(addresses.walk(book, stops)),
                         [start, self.index.steps["matched-threshold"], start, start])

    def test_duplicate_address_rejected(self):
        text = "#### 1.1.1. Start\nFirst.\n#### 1.1.2. End\nSecond."
        with self.assertRaisesRegex(ValueError, "duplicate address"):
            addresses.read(text, "repeat|Start\nrepeat|End")


if __name__ == "__main__":
    unittest.main()
