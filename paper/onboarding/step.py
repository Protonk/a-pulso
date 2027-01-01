"""Plan a reading, print a passage or exercise, and keep a workshop record."""

import argparse
from hashlib import sha256
from itertools import groupby
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import addresses

BOOK = addresses.read()
SEQUENCES = {
    "clocks.md": ("1.1.1", "1.1.2"),
    "coasts.md": ("1.2.4", "1.2.5", "1.2.6"),
    "dates.md": ("1.6.4", "1.6.5"),
    "peaks.md": ("1.9.6", "1.9.7", "1.9.8"),
    "windows.md": ("1.9.9", "1.9.10"),
    "history.md": (
        "1.9.11", "1.10.1", "1.10.2", "1.10.3",
        "1.10.4", "1.10.5", "1.10.6", "1.10.7",
    ),
    "centre.md": ("1.12.7", "1.12.8"),
    "rise.md": ("1.13.7", "1.13.8", "1.13.9"),
    "contact.md": ("1.19.15", "1.19.16"),
    "removal.md": ("1.20.1", "1.20.2", "1.20.3", "1.20.4", "1.20.5"),
    "interval.md": ("1.20.6", "1.20.7", "1.20.8", "1.20.9", "1.20.10"),
    "disc.md": ("1.20.11", "1.20.12", "1.20.13", "1.20.14", "1.20.15"),
    "zeros.md": ("1.20.16", "1.20.17"),
    "recent.md": ("1.20.18", "1.20.19", "1.20.20"),
    "ace.md": ("1.42.1", "1.42.2", "1.42.3", "1.42.4"),
    "pool.md": (
        "2.1", "2.2", "2.3", "2.4", "2.5", "2.6", "2.7", "2.8",
        "2.9", "2.10", "2.11", "2.12", "2.13", "2.14", "2.15", "2.16", "2.17", "2.18",
    ),
}
GUIDE = {step: name for name, steps in SEQUENCES.items() for step in steps}

# Start of the passage withheld until the reader has made a prediction.
REVEAL = {
    "2.1": "Start the return at",
    "2.2": "Half a second later",
    "2.3": "The surface velocity along the circle",
    "2.4": "In the row crossing the scuff",
    "2.5": "**First the long side.**",
    "2.6": "From 120 to 960 ticks",
    "2.7": "The readings agree",
    "2.8": "**What travels.**",
    "2.9": "Push through depth",
    "2.10": "The minus row reaches the line",
    "2.11": "By one second",
    "2.12": "At launch the discharge",
    "2.13": "The journey takes",
    "2.14": "We estimate",
    "2.15": "Multiply each signed sample",
    "2.16": "**Change one reading.**",
    "2.17": "**The ridge.**",
    "2.18": "**The same future.**",
}


def manuscript(text=None):
    if text is None:
        text = (HERE.parent / "A-PULSO.md").read_text(encoding="utf-8")
    pattern = r"^#{3,4} (1\.\d+\.\d+|2\.\d+)\. .*?(?=^#{1,4} |\Z)"
    pages = {}
    for match in re.finditer(pattern, text, re.M | re.S):
        if match[1] in pages:
            raise ValueError(f"Duplicate step §{match[1]}")
        pages[match[1]] = match[0].strip()
    return pages


def hint(step):
    answers = (HERE / "answers.md").read_text(encoding="utf-8")
    pattern = rf"^## §{re.escape(step)}\n\n(\*\*Hint\.\*\* .*?)(?=\n\n|\Z)"
    matches = re.findall(pattern, answers, re.M | re.S)
    if len(matches) != 1:
        raise ValueError(f"Expected one hint for §{step}")
    return matches[0].strip()


def exercise(step, questions=None, *, historical=False):
    if questions is None:
        questions = (HERE / GUIDE[step]).read_text(encoding="utf-8")
    sections = re.findall(rf"^## §{re.escape(step)}\n(.*?)(?=^## |\Z)", questions, re.M | re.S)
    if len(sections) != 1:
        raise ValueError(f"Expected one exercise for §{step}")
    pdf = "https://protonk.github.io/a-pulso/paper/A-PULSO.pdf"
    link = rf"^\[Read page (\d+)\]\({re.escape(pdf)}#page=\1\)$"
    if not historical:
        link = rf"^\[Read §({re.escape(step)})\]\({re.escape(BOOK[step].url)}\)$"
    parts = re.split(link, sections[0], flags=re.M)
    if len(parts) != 3 or not parts[2].strip():
        raise ValueError(f"Expected one reading link followed by a question for §{step}")
    return parts


def passage(step, view="all", pages=None):
    if pages is None:
        pages = manuscript()
    if step not in pages:
        raise ValueError(f"No such step §{step}. Use --list for the available numbers.")
    if view in ("pause", "reveal") and step not in REVEAL:
        raise ValueError("Prediction stops are available in §2. Use --reading for a proof step.")
    if view == "probe" and step not in GUIDE:
        return ("Pick one line. What can you infer from it? Give the reason. "
                "Which part of that argument, if any, is left for you?")
    if step not in GUIDE:
        if view in ("reading", "all"):
            return pages[step]
        raise ValueError(f"§{step} has no prepared exercise. Use --reading for the manuscript.")
    if view == "hint":
        return hint(step)

    before, number, after = exercise(step)
    if view in ("question", "probe"):
        return after.strip()
    page = pages[step]
    if view in ("pause", "reveal"):
        marker = "\n" + REVEAL[step]
        if page.count(marker) != 1:
            raise ValueError(f"Check the prediction stop for §{step}")
        start = page.index(marker)
        if view == "reveal":
            return page[start:].strip()
        page = page[:start]
    parts = (f"## §{number}", before, page)
    if view == "all":
        parts += (after,)
    return "\n\n".join(part.strip() for part in parts if part.strip())


def chunks(pages, size):
    if size < 1:
        raise ValueError("Choose at least one step per chunk.")
    proof = (key for key in pages if key.startswith("1."))
    for _, steps in groupby(proof, lambda key: key.rsplit(".", 1)[0]):
        steps = list(steps)
        for start in range(0, len(steps), size):
            batch = steps[start:start + size]
            words = sum(len(pages[key].split()) for key in batch)
            exercises = ", ".join(key for key in batch if key in GUIDE)
            title = pages[batch[0]].splitlines()[0].lstrip("# ")
            yield (f"{batch[0]} --through {batch[-1]}  {words} words  "
                   f"exercises: {exercises or '–'}  {title}")


def selection(pages, first, last):
    if first not in pages:
        raise ValueError(f"No such step §{first}. Use --list for the available numbers.")
    if last is None:
        return [first]
    if last not in pages or not first.startswith("1.") or not last.startswith("1."):
        raise ValueError("Give two existing proof steps in §1.")
    keys = list(pages)
    start, end = keys.index(first), keys.index(last)
    if start > end:
        raise ValueError("Give the steps in manuscript order.")
    return keys[start:end + 1]


def record(reader, steps, reading, plain):
    try:
        git = subprocess.run(["git", "rev-parse", "HEAD"], cwd=HERE, capture_output=True, text=True)
        revision = git.stdout.strip() or "unknown"
    except FileNotFoundError:
        revision = "unknown"
    digest = sha256(reading.encode()).hexdigest()
    return f"""## {reader} · {', '.join('§' + key for key in steps)}

Revision {revision}
Reading {'manuscript only' if plain else 'with available exercise introductions'}
Reading SHA-256 (UTF-8, excluding final newline) {digest}

Reader model and effort:
Material already seen, including inherited instructions:
Intended inference and evidence that would show it:
First claim and reason verbatim (name the step):
Exact question and first argument:
Observations, hints and revisions in order:
Changed case and independent attempt:
What the reader demonstrated, what required help and what remains untested:
Open difficulty or claim to pass on:"""


def check(pages):
    # Reuse the paper's pagination and verify it against the printed copy.
    sys.path.insert(0, str(HERE.parent))
    import build
    _, _, layout = build.manuscript()
    build.check_pages(build.SOURCE.with_suffix(".pdf").read_bytes(), layout)
    numbers = {key[:-1]: n for n, labels in enumerate(layout, 1) for key in labels}
    expected = [key for key in numbers if key.startswith("2.") or key.count(".") == 2]
    if list(pages) != expected:
        raise ValueError("Check the reading boundaries against the manuscript headings.")
    if len(GUIDE) != sum(map(len, SEQUENCES.values())):
        raise ValueError("A step appears in more than one sequence.")
    if set(REVEAL) != {key for key in pages if key.startswith("2.")}:
        raise ValueError("Check the pool prediction stops.")
    index = (HERE / "README.md").read_text(encoding="utf-8")
    for name, steps in [*SEQUENCES.items(), ("answers.md", tuple(GUIDE))]:
        if f"]({name})" not in index:
            raise ValueError(f"Missing link to {name} in README.md")
        text = (HERE / name).read_text(encoding="utf-8")
        if re.findall(r"^## §(.*)$", text, re.M) != list(steps):
            raise ValueError(f"Check the steps and their order in {name}")
        if name == "answers.md":
            continue
        for first, second in zip(steps, steps[1:]):
            group, n = first.rsplit(".", 1)
            if second.startswith(group + ".") and second != f"{group}.{int(n) + 1}":
                raise ValueError(f"Gap after §{first} in {name}")
        for step in steps:
            if step not in pages:
                raise ValueError(f"No §{step} for {name}")
            exercise(step)
            hint(step)
            if step in REVEAL:
                passage(step, "pause", pages)
    print(f"Checked {len(GUIDE) - len(REVEAL)} proof exercises and "
          f"{len(REVEAL)} pool experiments, including links and hints.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("step", nargs="?", help="a step number such as 1.2.4 or 2.1")
    parser.add_argument("--through", metavar="END", help="end a proof reading or record here, inclusive")
    parser.add_argument("--plain", action="store_true",
                        help="omit exercise introductions from a proof reading or record")
    views = parser.add_mutually_exclusive_group()
    for name in ("reading", "question", "hint", "pause", "reveal"):
        views.add_argument(f"--{name}", dest="view", action="store_const", const=name,
                           help=f"show only the {name}")
    views.add_argument("--probe", dest="view", action="store_const", const="probe",
                       help="show the prepared question or a general prompt")
    views.add_argument("--list", action="store_true", help="list steps and prepared exercises")
    views.add_argument("--chunks", type=int, metavar="N", help="plan groups of up to N proof steps")
    views.add_argument("--check", action="store_true", help="verify the paper and exercises")
    views.add_argument("--record", metavar="READER", help="print a local note template for the host")
    args = parser.parse_args()
    pages = manuscript()
    if args.list or args.check or args.chunks is not None:
        if args.step or args.through or args.plain:
            parser.error("give no step numbers for this command")
        if args.check:
            check(pages)
        elif args.list:
            for key, page in pages.items():
                guide = f"  [{GUIDE[key]}]" if key in GUIDE else ""
                print(page.splitlines()[0].lstrip("# ") + guide)
        else:
            print("\n".join(chunks(pages, args.chunks)))
        return
    if not args.step:
        parser.error("give a step number or use --list")
    if (args.through or args.plain) and args.view != "reading" and args.record is None:
        parser.error("--through and --plain need --reading or --record")
    steps = selection(pages, args.step, args.through)
    if args.plain and not args.step.startswith("1."):
        parser.error("--plain is for proof steps. Use --pause at the pool.")
    if args.record is not None or args.view == "reading":
        reading = "\n\n".join(pages[key] if args.plain else passage(key, "reading", pages)
                              for key in steps)
        print(record(args.record, steps, reading, args.plain) if args.record is not None else reading)
    else:
        print(passage(args.step, args.view or "all", pages))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RuntimeError) as error:
        sys.exit(f"step.py: {error}")
