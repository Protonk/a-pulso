"""Check and trace the editorial decisions behind the subject index."""

import argparse
from collections import defaultdict
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import re
import sys
import unicodedata

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "paper"))
import addresses


AUDITS = {
    "Pressure": re.compile(r"\bpressures?\b", re.I),
    "Smoothness": re.compile(r"\bsmooth\w*\b", re.I),
}


def lines(group, width):
    paths = sorted((HERE / group).glob("*.psv")) if (HERE / group).is_dir() else [HERE / group]
    for path in paths:
        for n, line in enumerate(path.read_text().splitlines(), 1):
            if not line or line.startswith("#"):
                continue
            loc = f"{path.relative_to(HERE)}:{n}"
            row = line.split("|", width-1)
            if len(row) != width or not all(s and s.strip() == s for s in row):
                raise ValueError(f"{loc} expected {width} fields")
            yield loc, row


def alphabet(text):
    return "".join(c for c in unicodedata.normalize("NFD", text.casefold()) if c.isalnum())


@dataclass(frozen=True)
class Cell:
    id: str
    key: str
    heading: str
    sense: str
    fragment: str
    where: str

    @property
    def excluded(self):
        return self.id.startswith("!")


class Index:
    def __init__(self, book=None):
        self.book = addresses.read() if book is None else book
        self.steps = {p.key: p for p in self.book.values()}
        self.position = {k: i for i, k in enumerate(self.steps)}
        self.cells, self.heads = {}, defaultdict(list)
        for loc, row in lines("cells", 5):
            cell = Cell(*row, loc)
            if cell.id in self.cells or not re.fullmatch(r"!?[a-z][a-z0-9-]*", cell.id):
                raise ValueError(f"{loc} duplicate or invalid ID {cell.id}")
            self.cells[cell.id] = cell
            if not cell.excluded:
                self.heads[cell.heading].append(cell)
        for group in self.heads.values():
            group.sort(key=lambda c: self.position.get(c.key, -1))
        self.links = list(lines("links", 5))
        self.questions = list(lines("questions", 5))
        self.alias = {}
        for loc, (cue, head) in lines("see.psv", 2):
            if cue in self.alias or head not in self.heads:
                raise ValueError(f"{loc} check redirect {cue} to {head}")
            self.alias[cue] = head
        self.names = sorted([*self.heads, *self.alias], key=alphabet)
        if len({h.casefold() for h in self.names}) != len(self.names):
            raise ValueError("duplicate heading or redirect")

    def related(self, heading):
        return sorted({self.cells[b].heading for _, (a, _, b, show, _) in self.links
                       if show == "yes" and self.cells[a].heading == heading}, key=alphabet)

    def heading(self, term):
        names = {s.casefold(): s for s in self.names}
        word = term.casefold()
        if word in names:
            return names[word]
        # A plural can be a heading in its own right. Prefer the printed form.
        if word.endswith("s"):
            return names.get(word[:-1])
        return names.get(word + "s")

    def check(self):
        seen, covered = set(), set()
        audited = {heading: set() for heading in AUDITS}
        for c in self.cells.values():
            if c.key not in self.steps:
                raise ValueError(f"{c.where} missing step {c.key}")
            text = " ".join(self.steps[c.key].text.split())
            if text.count(c.fragment) != 1:
                raise ValueError(f"{c.where} check anchor of {c.id}")
            label = (c.heading.casefold(), c.sense.casefold())
            if label in seen:
                raise ValueError(f"{c.where} repeated distinction {label}")
            seen.add(label)
            if not c.excluded:
                covered.add(c.key)
            if c.heading in AUDITS:
                pos = text.index(c.fragment)
                hits = list(AUDITS[c.heading].finditer(c.fragment))
                if len(hits) != 1:
                    raise ValueError(f"{c.where} expected one occurrence for {c.heading}")
                hit = (c.key, pos + hits[0].start(), hits[0].group())
                if hit in audited[c.heading]:
                    raise ValueError(f"{c.where} double count for {c.heading}")
                audited[c.heading].add(hit)
        for p in self.steps.values():
            if p.text and p.key not in covered:
                raise ValueError(f"no positive decision for {p.key}")
        for head, pattern in AUDITS.items():
            literal = {(p.key, m.start(), m.group()) for p in self.steps.values()
                       for m in pattern.finditer(" ".join(p.text.split()))}
            if literal != audited[head]:
                raise ValueError(f"review {head.lower()} at {audited[head] ^ literal}")
            # A title can repeat a term. Require evidence in that passage's body.
            titles = {p.key for p in self.steps.values() if pattern.search(p.title)}
            missing = titles - {key for key, _, _ in literal}
            if missing:
                raise ValueError(f"review {head.lower()} titles {sorted(missing)}")
        self.check_links()
        self.check_questions()

    def positive(self, id, loc):
        if id not in self.cells or self.cells[id].excluded:
            raise ValueError(f"{loc} expected a printed entry at {id}")
        return self.cells[id]

    def check_links(self):
        pairs = set()
        for loc, (a, relation, b, show, why) in self.links:
            left, right = self.positive(a, loc), self.positive(b, loc)
            if a == b or (a, b) in pairs or show not in {"yes", "no"}:
                raise ValueError(f"{loc} check link {a} to {b}")
            pairs.add((a, b))
            if relation not in {"uses", "extends", "comparison", "contrast", "source"}:
                raise ValueError(f"{loc} unknown relation {relation}")
            if show == "yes" and left.heading == right.heading:
                raise ValueError(f"{loc} circular See also")

    def check_questions(self):
        seen = set()
        for loc, (cue, question, target, rivals, words) in self.questions:
            options = [target, *rivals.split(",")]
            if question in seen or len(set(options)) != len(options):
                raise ValueError(f"{loc} repeated question or choice")
            seen.add(question)
            for id in options:
                self.positive(id, loc)
            hits = [c.id for c in self.heads.get(cue, ()) if words.casefold() in c.sense.casefold()]
            if hits != [target]:
                raise ValueError(f"{loc} expected {target} alone, got {hits}")

    def reviews(self):
        """Reopen changed passages and every participant in an edited comparison."""
        def digest(text):
            return sha256(text.encode()).hexdigest()[:24]

        def entry(c):
            return "|".join((c.id, c.key, c.heading, c.sense, addresses.stable(c.fragment, self.book)))

        decisions = defaultdict(list)
        for c in self.cells.values():
            decisions[c.key].append(entry(c))
            for cue, head in self.alias.items():
                if c.heading == head:
                    decisions[c.key].append(f"See|{cue}|{head}")
        for loc, row in self.links + self.questions:
            a, _, b, d, _ = row
            ids = [a, b] if Path(loc).parts[0] == "links" else [b, *d.split(",")]
            cells = [self.cells[id] for id in ids]
            record = "|".join(row + [entry(c) for c in cells])
            for key in {c.key for c in cells}:
                decisions[key].append(record)
        for k, p in sorted(self.steps.items()):
            text = " ".join((p.title + "\n" + p.text).split())
            yield k, digest(addresses.stable(text, self.book)), digest("\n".join(sorted(decisions[k])))

    def verify(self):
        self.check()
        old = [tuple(row) for _, row in lines("reviewed.psv", 3)]
        new = list(self.reviews())
        if new != old:
            changed = sorted({row[0] for row in set(old) ^ set(new)})
            raise ValueError("reopen reviews for " + " ".join(changed))

    def trace(self, term):
        title = self.heading(term)
        if term in self.steps:
            title = None
        if title in self.alias:
            print(title, "→", self.alias[title])
            title = self.alias[title]
        key = term.lstrip("§")
        if key in self.book:
            key = self.book[key].key
        if key in self.steps and not any(c.key == key for c in self.cells.values()):
            prefix = self.steps[key].number + "."
            for p in self.steps.values():
                if p.number.startswith(prefix):
                    print(f"§{p.number}  {p.title} [{p.key}]")
            return
        ids = [c.id for c in self.cells.values() if c.heading == title or c.id == term
               or c.key == key and title is None]
        if not ids:
            raise ValueError(f"no entry for {term}")
        for id in sorted(ids, key=lambda i: self.position.get(self.cells[i].key, -1)):
            c = self.cells[id]
            p = self.steps.get(c.key)
            print(f"{c.where}  {c.id}  {c.heading}  {c.sense}")
            if p:
                print(f"  §{p.number}  {c.key}  {p.title}\n  {p.url}")
                if " ".join(p.text.split()).count(c.fragment) != 1:
                    print("  CHECK FRAGMENT")
            else:
                print(f"  MISSING {c.key}")
            print(" ", c.fragment)
            for loc, row in self.links + self.questions:
                left, _, right, rivals, _ = row
                ends = [left, right] if Path(loc).parts[0] == "links" else [right, *rivals.split(",")]
                if id in ends:
                    print(" ", loc, " · ".join(row))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--trace", metavar="TERM", help="heading, sense ID, permanent ID or number")
    mode.add_argument("--draft", action="store_true", help="check decisions before review")
    mode.add_argument("--review", nargs="+", metavar="ID", help="show candidate reviews for these passages")
    args = parser.parse_args()
    data = Index()
    if args.trace:
        return data.trace(args.trace)
    if args.draft or args.review:
        data.check()
    else:
        data.verify()
    if args.review:
        todo = {p.key for p in addresses.walk(data.book, args.review)}
        for row in data.reviews():
            if row[0] in todo:
                print("|".join(row))
        return
    print(f"{len(data.steps)} passages, {len(data.heads)} headings, {len(data.alias)} redirects, "
          f"{sum(map(len, data.heads.values()))} locators, {len(data.links)} links, "
          f"{len(data.questions)} questions.")


if __name__ == "__main__":
    main()
