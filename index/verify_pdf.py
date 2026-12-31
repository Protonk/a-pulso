"""Read back each printed row and the destination under its label (Poppler, pypdf)."""

from collections import defaultdict
from pathlib import Path
import argparse
import re
import sys
import subprocess
import unicodedata
import xml.etree.ElementTree as ET

from pypdf import PdfReader

sys.path.insert(0, str(Path(__file__).resolve().parent))
import catalogue
import print_index


def compact(s):
    return "".join(unicodedata.normalize("NFKC", s).split())


def boxes(pdf):
    raw = subprocess.check_output(["pdftotext", "-bbox", str(pdf), "-"])
    for page in ET.fromstring(raw).iterfind(".//{*}page"):
        height = float(page.get("height"))
        words = []
        for w in page.iterfind("{*}word"):
            x, y, r, b = [float(w.get(k)) for k in ("xMin", "yMin", "xMax", "yMax")]
            words.append((x, height - (y+b)/2, r, w.text or ""))
        yield words


def annotations(page):
    for ref in page.get("/Annots", []):
        a = ref.get_object()
        action = a.get("/A")
        if action and action["/S"] == "/GoTo":
            yield tuple(map(float, a["/Rect"])), action["/D"]


def check_row(row, words, links):
    label = row.label
    if row.kind == "continued":
        label = "(continued)"
    expected = compact(row.text + label)
    actual = compact("".join(t for x, y, r, t in words))
    if expected != actual:
        raise ValueError(f"printed row {actual!r}, expected {expected!r}")
    if not row.destination:
        return
    x, y, end, t = words[-1]
    hits = [dest for (l, b, r, u), dest in links
            if l <= (x+end)/2 <= r and b <= y <= u]
    if hits != [row.destination]:
        raise ValueError(f"{actual} links to {hits}, expected {row.destination}")


def check_column(rows, words, links, check_target):
    by_line = defaultdict(list)
    for x, y, r, t in words:
        by_line[round(y, 1)].append((x, y, r, t))
    printed = [sorted(line) for _, line in sorted(by_line.items(), reverse=True)]
    expected = [row for row in rows if row.kind != "space"]
    if len(printed) != len(expected):
        raise ValueError(f"expected {len(expected)} lines, found {len(printed)}")
    for row, line in zip(expected, printed):
        check_row(row, line, links)
        if row.kind == "heading":
            check_target(print_index.target(row.text), line[0][1])


def verify(pdf):
    data = catalogue.Index()
    data.verify()
    pages = print_index.layout(data)
    doc = PdfReader(pdf)
    names = doc.named_destinations
    start = doc.get_destination_page_number(names["subject-index"])
    if start + len(pages) != len(doc.pages):
        raise ValueError("subject index length changed")
    seen = set()
    nav = {}
    for head in data.names:
        nav.setdefault(catalogue.alphabet(head)[0], print_index.target(head))
    pages_read = 0
    for n, (page, words) in enumerate(zip(doc.pages, boxes(pdf))):
        pages_read += 1

        def check_target(key, y):
            dest = names[key]
            if doc.get_destination_page_number(dest) != n or abs(float(dest.top) - y) > 13:
                raise ValueError(f"{key} misses its heading on folio {n+1}")
            seen.add(key)

        links = list(annotations(page))
        if n < start:
            for x, y, r, word in words:
                if abs(x - 61.2) < 1 and word.endswith(".") and word[:-1] in data.book:
                    p = data.book[word[:-1]]
                    if "ap-" + p.key not in seen:
                        check_target("ap-" + p.key, y)
            # Include links in the notes and prose even when neighbours share a folio.
            for (l, b, r, u), dest in links:
                if not dest.startswith("ap-"):
                    continue
                text = "".join(t for x, y, right, t in words
                               if l-1 <= (x+right)/2 <= r+1 and b <= y <= u)
                for ref in re.findall(r"§(\d+(?:\.\d+)*)", text):
                    if data.book[ref].key != dest[3:]:
                        raise ValueError(f"printed §{ref} goes to {dest} on folio {n+1}")
            if n == 0 and not any(d == "subject-index" for _, d in links):
                raise ValueError("missing entry from introduction")
            continue
        left, right = pages[n-start]
        top = (["subject-index"] if n > start else []) + list(nav.values())
        expected = top + [row.destination for col in (left, right) for row in col if row.destination]
        if expected != [d for _, d in links]:
            raise ValueError(f"wrong named links on folio {n+1}")
        for col, side in [(left, False), (right, True)]:
            here = [w for w in words if (w[0] > 306) == side and 56 < w[1] < 709]
            check_column(col, here, links, check_target)
    required = {"ap-" + k for k in data.steps} | {print_index.target(h) for h in data.names}
    if pages_read != len(doc.pages) or seen != required:
        raise ValueError(f"check headings {seen ^ required}")
    print(f"Read back {len(data.steps)} passage destinations, {len(data.names)} index headings "
          f"and {sum(map(len, data.heads.values()))} labelled links on {len(pages)} index pages.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", type=Path, nargs="?",
                        default=catalogue.addresses.SOURCE.with_suffix(".pdf"))
    verify(parser.parse_args().pdf)
