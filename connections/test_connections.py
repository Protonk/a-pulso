"""Small regressions for the boundary between a reviewed claim and a file."""

import json
import unittest

import check
import kernel


class Connections(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = check.build.SOURCE.read_text()
        cls.passages = check.routes((check.HERE / "passages.txt").read_text())
        cls.pins = json.loads(check.PINS.read_text())

    def test_no_isolated_circuit(self):
        # Every target exists and every step can be reached from somewhere.
        with self.assertRaisesRegex(ValueError, "cannot reach"):
            check.routes("state Questions.a fresh-clock\nfresh-clock Questions.b state\n"
                         "keep-signed-changes Questions.c guarantee-before-first-instruction\nguarantee-before-first-instruction Questions.d keep-signed-changes")

    def test_step_on_same_page(self):
        # The destination folio alone would let this change through.
        old = self.pins["helper_price"]["note"]
        altered = self.text.replace(old, old.replace("§1.6.2", "§1.6.3"))
        with self.assertRaisesRegex(ValueError, "destinations"):
            check.notes(altered, self.passages)

    def test_marker_moves_in_same_step(self):
        old = self.pins["one_word"]["paragraph"]
        tag = "[^one_word]"
        moved = tag + old.replace(tag, "")
        records = check.notes(self.text.replace(old, moved), self.passages)
        with self.assertRaisesRegex(ValueError, "paragraph"):
            check.compare(records, self.pins, complete=False)

    def test_expanded_hypothesis(self):
        # A section premise may change while the statement stays identical.
        altered = dict(self.pins)
        altered["join_endpoint"] = dict(altered["join_endpoint"], type_sha256="changed")
        with self.assertRaisesRegex(ValueError, "type_sha256"):
            check.compare(altered, self.pins)

    def test_uncompiled_theorem(self):
        # A theorem-shaped comment is insufficient even with a real name.
        with self.assertRaisesRegex(ValueError, "compiled theorem"):
            kernel.statement("(*\nLemma note : True.\nProof. exact I. Qed.\n*)",
                             "note", "Connections.Test.note", {})

    def test_unreviewed_assumption(self):
        with self.assertRaises(ValueError):
            kernel.assumptions("test", "Axioms:\nLocal.arrived : forall x, present x")


if __name__ == "__main__":
    unittest.main()
