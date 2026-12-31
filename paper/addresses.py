"""Persistent passage names. The heading supplies the current printed number."""

from dataclasses import dataclass
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "A-PULSO.md"
REGISTRY = HERE / "steps.psv"
PDF = "https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-"
HEADING = re.compile(r"^#{2,4} (\d+(?:\.\d+)*)\. (.+)$", re.M)


@dataclass(frozen=True)
class Passage:
    key: str
    number: str
    title: str
    text: str

    @property
    def url(self):
        return PDF + self.key


def read(text=None, registry=None):
    """An edit to a title needs a deliberate decision to retain or split its ID."""
    if text is None:
        text = SOURCE.read_text()
    if registry is None:
        registry = REGISTRY.read_text()
    keys = {}
    for line in registry.splitlines():
        if not line or line.startswith("#"):
            continue
        key, title = line.split("|", 1)
        if not re.fullmatch(r"[a-z][a-z0-9-]*", key) or title in keys:
            raise ValueError(f"invalid step ID or duplicate heading in {line}")
        keys[title] = key
    found = list(HEADING.finditer(text))
    book, used = {}, set()
    for i, match in enumerate(found):
        number, title = match.groups()
        key = keys.pop(title, None)
        if not key or key in used or number in book:
            raise ValueError(f"missing or duplicate address for §{number} {title}")
        used.add(key)
        end = found[i+1].start() if i+1 < len(found) else len(text)
        book[number] = Passage(key, number, title, text[match.end():end].strip())
    if keys or not book:
        raise ValueError(f"check missing headings in the manuscript {sorted(keys)}")
    return book


def stable(text, book):
    """Review the target of a section reference, independent of its current number."""
    return re.sub(r"§(\d+(?:\.\d+)*)", lambda m: "§{" + book[m[1]].key + "}", text)


def aliases():
    routes = HERE.parent / "connections" / "passages.txt"
    return {parts[1].split(".")[1]: parts[0] for row in routes.read_text().splitlines()
            if row and not row.startswith("#") for parts in [row.split()]}


def lean_guide(book):
    lines = (HERE / "Check.lean").read_text().splitlines()
    guide = {}
    for line, text in enumerate(lines, 1):
        heading = re.fullmatch(r"-- §([\d.]+)\. (.+)", text)
        if heading:
            number, title = heading.groups()
            if number in guide or book[number].title != title:
                raise ValueError(f"check heading at Check.lean:{line}")
            guide[number] = line, []
        if text.startswith("#check "):
            guide[number][1].append(text[7:])
    if list(guide) != [n for n in book if n.count(".") == 2 or n.startswith("2.")]:
        raise ValueError("check order and coverage of the Lean reading guide")
    return guide


def walk(book, stops):
    """A teaching order may revisit any stop without adding a proof dependency."""
    by_name = {p.key: p for p in book.values()}
    notes = aliases()
    for term in stops:
        term = term.lstrip("§")
        if term in book:
            yield book[term]
        else:
            yield by_name[notes.get(term, term)]


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("steps", nargs="*", help="permanent IDs, § numbers or note names")
    parser.add_argument("--read", action="store_true", help="include the manuscript text")
    parser.add_argument("--lean", action="store_true", help="include the guide's inputs")
    args = parser.parse_args()
    book = read()
    guide = lean_guide(book)
    for p in walk(book, args.steps or book):
        print(f"§{p.number} {p.title} [{p.key}]")
        print(p.url)
        if args.read:
            print(p.text, "\n")
        if args.lean and p.number in guide:
            line, decls = guide[p.number]
            print(f"paper/Check.lean:{line}", *decls, sep="\n  ")
