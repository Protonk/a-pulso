"""Give one shared step a fresh leaf and verify the new copy in a temporary directory."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from pypdf import PdfReader

import verify_pdf
from catalogue import addresses

sys.path.insert(0, str(addresses.HERE.parent / "connections"))
import check
from check import build


def positions(path):
    doc = PdfReader(path)
    return {name[3:]: doc.get_destination_page_number(d)
            for name, d in doc.named_destinations.items() if name.startswith("ap-")}


def trial(path, step):
    before = positions(addresses.SOURCE.with_suffix(".pdf"))
    try:
        build.CONTINUATIONS.remove(step.number)
        path.write_bytes(build.reading_copy())
        _, _, pages = build.manuscript()
    finally:
        build.CONTINUATIONS.add(step.number)
    after = positions(path)
    verify_pdf.verify(path)
    keys = [p.key for p in check.BOOK.values()]
    moved = set(keys[keys.index(step.key):])
    if after != {k: before[k] + int(k in moved) for k in keys}:
        raise ValueError("unexpected movement of passage addresses")
    routes = check.routes((check.HERE / "passages.txt").read_text())
    records = check.notes(addresses.SOURCE.read_text(), routes)
    check.printed(records, pages, path)
    sources = {m: (check.HERE / f"{m}.v").read_text() for m in check.MODULES}
    check.guide(records, sources, (check.HERE / "README.md").read_text(),
                (addresses.HERE / "Check.lean").read_text())
    check.compare(records, json.loads(check.PINS.read_text()), complete=False)
    print(f"Moved {len(moved)} passages. All {len(records)} notes retained their reviewed claims.")


if __name__ == "__main__":
    book = addresses.read()
    key = sys.argv[1] if len(sys.argv) > 1 else "find-rapid-rise-strictly-before-last-test"
    step, = addresses.walk(book, [key])
    if step.number not in build.CONTINUATIONS:
        raise SystemExit("Choose a step that shares its predecessor’s page.")
    with TemporaryDirectory() as tmp:
        trial(Path(tmp) / "reflow.pdf", step)
