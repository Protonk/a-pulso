"""Damage a copy of the printed index, keeping every page and link count intact."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
import sys

from pypdf import PdfWriter
from pypdf.generic import NameObject, TextStringObject

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_pdf


class Printed(unittest.TestCase):
    def test_swap_links_to_neighbours(self):
        source = verify_pdf.catalogue.addresses.SOURCE.with_suffix(".pdf")
        doc = PdfWriter(clone_from=source)
        data = verify_pdf.catalogue.Index()
        keys = ["ap-" + data.book[n].key for n in ("1.6.2", "1.6.3")]
        dest = doc.named_destinations
        self.assertEqual(*[doc.get_destination_page_number(dest[k]) for k in keys])
        self.assertNotEqual(*[dest[k].top for k in keys])
        # Swap on one leaf so that a count by originating page would also pass.
        for page in doc.pages[doc.get_destination_page_number(dest["subject-index"]):]:
            actions = {}
            for ref in page.get("/Annots", []):
                action = ref.get_object()["/A"]
                if action.get("/D") in keys:
                    actions[action["/D"]] = action
            if len(actions) == 2:
                break
        self.assertEqual(set(actions), set(keys))
        for k, other in zip(keys, keys[::-1]):
            actions[k][NameObject("/D")] = TextStringObject(other)
        with TemporaryDirectory() as directory:
            changed = Path(directory) / "wrong.pdf"
            doc.write(changed)
            with self.assertRaisesRegex(ValueError, "links to|wrong named links"):
                verify_pdf.verify(changed)


if __name__ == "__main__":
    unittest.main()
