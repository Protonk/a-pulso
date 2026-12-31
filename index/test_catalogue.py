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

    def test_wrong_caption_in_the_same_step(self):
        self.index.check()
        peak = self.index.cells["clocks-peak"]
        zero = self.index.cells["problem-zero"]
        self.assertEqual((peak.key, peak.heading), (zero.key, zero.heading))
        # Exchange just the captions. Both locators still lead to the right step.
        entries = self.index.heads[peak.heading]
        for cell, other in ((peak, zero), (zero, peak)):
            changed = replace(cell, sense=other.sense)
            entries[entries.index(cell)] = self.index.cells[cell.id] = changed
        with self.assertRaisesRegex(ValueError, "expected clocks-peak alone.*problem-zero"):
            self.index.check_questions()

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
