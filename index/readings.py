"""Recount the first sittings and check which saved terms the new edition serves."""

from collections import Counter
import catalogue

# Entries answering the same question at the original passage in this edition.
# Keep the scoring key of the original trial separate.
ROUTES = {
    "problem-acceleration": ("lookup-mean",),
    "clocks-peak": ("lookup-arrival", "lookup-kick"),
    "clocks-diameter": (),
    "terminal-distance": ("lookup-join",),
    "terminal-absolute": ("lookup-work", "lookup-interchange", "lookup-defect", "lookup-cancel"),
    "terminal-tips": ("lookup-stroke",),
}


def inspect():
    data = catalogue.Index()
    data.verify()
    names = {name.casefold(): data.alias.get(name, name) for name in data.names}
    results = Counter()
    observed = set()
    for loc, (reader, card, term, first, other, full, second) in catalogue.lines("readings.psv", 7):
        if (reader, card) in observed or (first == "-" and other != "-"):
            raise ValueError(f"{loc} check first record")
        observed.add((reader, card))
        for i in (card, first, other, full, second):
            if i != "-":
                data.positive(i, loc)
        key = data.cells[card].key

        def same(i):
            return i != "-" and data.cells[i].key == key

        heading = names.get(term.casefold())
        resolved = data.heading(term)
        now = {c.id for c in data.heads.get(data.alias.get(resolved, resolved), ())}
        matches = now.intersection([card, *ROUTES[card]])
        if len(matches) != 1 or not all(same(i) for i in matches):
            raise ValueError(f"{loc} check alternative paths")
        if heading is None:
            print(f"{reader} {term!r} resolves to {resolved!r} using the singular heading")
        measures = [first != "-", same(first), first == card, same(full), full == card,
                    heading is not None, bool(matches)]
        labels = ["available", "step", "exact", "later step", "later exact", "literal now", "trace now"]
        for label, value in zip(labels, measures):
            results[reader[0], label] += value
    if observed != {(r, c) for r in ("F1", "F2", "F3", "I1", "I2", "I3") for c in ROUTES}:
        raise ValueError("check reader and card coverage")
    for side in "FI":
        print(side, {k: n for (s, k), n in results.items() if s == side})


if __name__ == "__main__":
    inspect()
