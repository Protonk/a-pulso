"""Check the footnotes, proof guide and their mathematical inputs."""

import argparse
import json
from pathlib import Path
import re
import sys


HERE = Path(__file__).resolve().parent
PAPER = HERE.parent / "paper"
sys.path.insert(0, str(PAPER))
import build
import addresses

BOOK = addresses.read()
NUMBERS = {p.key: p.number for p in BOOK.values()}

GUIDE = "https://github.com/Protonk/a-pulso/blob/main/connections/README.md#"
PINS = HERE / "pins.json"
MODULES = ("Questions", "Edits", "Shear", "Rows", "Return")
NOTE = re.compile(r"^\[\^(\w+)\]: (.+)$", re.M)
STEP = re.compile(r"^#### (1\.\d+\.\d+)\. .+?$", re.M)


def routes(text):
    result = {}
    for line in text.splitlines():
        if not line or line.startswith("#"):
            continue
        key, theorem, *targets = line.split()
        step = NUMBERS[key]
        exits = [NUMBERS[k] for k in targets]
        module, name = theorem.split(".")
        if step in result or module not in MODULES or any(name == row[1] for row in result.values()):
            raise ValueError(f"duplicate or unknown passage {line}")
        if len(set(exits)) != len(exits) or step in exits or not exits:
            raise ValueError(f"check destinations of §{step}")
        result[step] = (module, name, exits)
    # A reader can return from any starting step. Two outgoing notes
    # may independently apply the same earlier lemma.
    for start in result:
        todo, seen = [start], set()
        while todo:
            step = todo.pop()
            if step not in result:
                raise ValueError(f"missing destination §{step}")
            if step not in seen:
                seen.add(step)
                todo.extend(result[step][2])
        if seen != set(result):
            raise ValueError(f"cannot reach {sorted(result.keys()-seen)} from §{start}")
    return result


def notes(text, passages):
    expected = {row[1] for row in passages.values()}
    if (len(NOTE.findall(text)) != len(expected) or text.count("[^") != 2*len(expected)
            or text.count(GUIDE) != len(expected) or "^[" in text):
        raise ValueError("check the set of named notes and proof links")
    records = {}
    starts = list(STEP.finditer(text))
    for i, heading in enumerate(starts):
        step = heading[1]
        if step not in passages:
            continue
        module, name, exits = passages[step]
        end = starts[i+1].start() if i+1 < len(starts) else text.index("\n## 2.", heading.end())
        section = text[heading.end():end]
        body = NOTE.sub("", section)
        marker = f"[^{name}]"
        if body.count(marker) != 1 or GUIDE in body:
            raise ValueError(f"check note marker or proof in §{step}")
        found = NOTE.findall(section)
        if len(found) != 1 or found[0][0] != name:
            raise ValueError(f"expected one definition of {name} in §{step}")
        note = found[0][1]
        if (not note.endswith(f" [Proof]({GUIDE}{name})")
                or re.findall(r"§(\d+(?:\.\d+)*)", note) != exits):
            raise ValueError(f"check proof and destinations of {name}")
        paragraph = next(p for p in body.strip().split("\n\n") if marker in p)
        records[name] = dict(step=step, module=module, exits=exits,
                             paragraph=paragraph, note=note)
    if set(records) != expected:
        raise ValueError("a connected step is absent from the manuscript")
    return records


def printed(records, layout, pdf):
    """Inspect Poppler's resolved link text and pages in the printed notes."""
    pages = {k[:-1]: n for n, keys in enumerate(layout, 1) for k in keys}
    annotations = build.run("pdfinfo", "-url", str(pdf)).decode()
    proofs = re.findall(r"^\s*(\d+)\s+Annotation\s+" + re.escape(GUIDE) + r"(\w+)", annotations, re.M)
    if sorted(proofs) != sorted((str(pages[r["step"]]), name) for name, r in records.items()):
        raise ValueError("proof links landed on unexpected pages")
    for name, record in records.items():
        page = str(pages[record["step"]])
        xml = build.run("pdftohtml", "-xml", "-stdout", "-i", "-f", page, "-l", page,
                        str(pdf)).decode()
        prefix, proof, _ = xml.partition(f'<a href="{GUIDE}{name}">Proof</a>')
        links = re.findall(r'<a href="[^"]*\.html#(\d+)">§([\d.]+[0-9])</a>', prefix)
        expected = [(str(pages[k]), k) for k in record["exits"]]
        if not proof or links[-len(expected):] != expected:
            raise ValueError(f"check printed destinations for {name}: {links[-len(expected):]}")
        record["address"] = BOOK[record["step"]].key


def line_at(text, offset):
    return text.count("\n", 0, offset) + 1


def guide_links(name, record, source, lean):
    proof = re.search(rf"^(?:Theorem|Lemma) ({name})\b", source, re.M)
    reference = re.search(r"^-- §" + re.escape(record["step"]) + r"\. ", lean, re.M)
    if not proof or not reference:
        raise ValueError(f"missing declaration or Lean reading for {name}")
    line = line_at(source, proof.start())
    ref = line_at(lean, reference.start())
    return (f'[§{record["step"]}]({BOOK[record["step"]].url}) · '
            f'[Rocq]({record["module"]}.v#L{line}) · '
            f'[Lean inputs](../paper/Check.lean#L{ref})')


def guide(records, sources, text, lean):
    for name, record in records.items():
        header = f"\n## {name}\n"
        if text.count(header) != 1:
            raise ValueError(f"check guide heading {name}")
        section = text.split(header)[1].split("\n## ")[0].strip()
        links = guide_links(name, record, sources[record["module"]], lean)
        if not section.startswith(links + "\n\n"):
            raise ValueError(f"check the guide for {name}, expected\n{links}")
        record["guide"] = section[len(links)+2:]


def compare(actual, pinned, complete=True):
    if not actual or set(actual) != set(pinned):
        raise ValueError("review changed set of pins")
    for name, record in actual.items():
        old = pinned[name]
        fields = set(record) | set(old) if complete else set(record)
        for field in sorted(fields):
            if record.get(field) != old.get(field):
                raise ValueError(f"review {name}, changed {field}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--refresh", action="store_true",
                      help="write candidates for review after the full audit")
    mode.add_argument("--paper", action="store_true",
                      help="check the reading copy and guide only")
    args = parser.parse_args()
    records = notes(build.SOURCE.read_text(), routes((HERE / "passages.txt").read_text()))
    pdf = build.SOURCE.with_suffix(".pdf")
    _, _, layout = build.manuscript()
    build.check_pages(pdf.read_bytes(), layout)
    printed(records, layout, pdf)
    if {p.relative_to(HERE).as_posix() for p in HERE.rglob("*.v")} != {m+".v" for m in MODULES}:
        raise ValueError("check module registration and compilation order")
    sources = {m: (HERE / f"{m}.v").read_text() for m in MODULES}
    guide(records, sources, (HERE / "README.md").read_text(), (PAPER / "Check.lean").read_text())
    if not args.refresh:
        pinned = json.loads(PINS.read_text())
        compare(records, pinned, complete=False)
    print(f'Checked {len(records)} notes and {sum(len(r["exits"]) for r in records.values())} '
          'printed routes. Every starting step reaches every other.')
    if args.paper:
        return
    from kernel import audit
    audit(sources, records)
    if args.refresh:
        PINS.write_text(json.dumps(records, ensure_ascii=False, indent=2) + "\n")
        print("Review the changes in connections/pins.json against the proofs.")
    else:
        compare(records, pinned)
        print("All reviewed pins match.")


if __name__ == "__main__":
    try:
        main()
    except ValueError as error:
        sys.exit(str(error))
