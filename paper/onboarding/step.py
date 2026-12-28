"""Read one proof step or Freeboard experiment, with an optional exercise."""

import argparse
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
SEQUENCES = {
    "clocks.md": ("1.1.1", "1.1.2"),
    "coasts.md": ("1.2.4", "1.2.5", "1.2.6"),
    "peaks.md": ("1.9.6", "1.9.7", "1.9.8"),
    "windows.md": ("1.9.9", "1.9.10"),
    "history.md": (
        "1.9.11", "1.10.1", "1.10.2", "1.10.3",
        "1.10.4", "1.10.5", "1.10.6", "1.10.7",
    ),
    "centre.md": ("1.12.7", "1.12.8"),
    "contact.md": ("1.19.15", "1.19.16"),
    "pool.md": ("2.1", "2.2", "2.3", "2.4", "2.5", "2.6", "2.7"),
}
GUIDE = {step: name for name, steps in SEQUENCES.items() for step in steps}

# Start of the passage withheld until the reader has made a prediction.
REVEAL = {
    "2.1": "The first replay gives",
    "2.2": "~~~\nh.free()",
    "2.3": "~~~\n[0, 1, 2].map",
    "2.4": "In the row crossing the scuff",
    "2.5": "~~~\nMath.min(...a.candidates",
    "2.6": "~~~\nconsole.table(arrival.clocks())",
    "2.7": "~~~\n[p.product, q.product]",
}


def manuscript():
    text = (HERE.parent / "A-PULSO.md").read_text(encoding="utf-8")
    pattern = r"^#{3,4} (1\.\d+\.\d+|2\.\d+)\. .*?(?=^#{1,4} |\Z)"
    return {m[1]: m[0].strip() for m in re.finditer(pattern, text, re.M | re.S)}


def hint(step):
    answers = (HERE / "answers.md").read_text(encoding="utf-8")
    pattern = rf"^## §{re.escape(step)}\n\n(\*\*Hint\.\*\* .*?)(?=\n\n|\Z)"
    matches = re.findall(pattern, answers, re.M | re.S)
    if len(matches) != 1:
        raise ValueError(f"Expected one hint for §{step}")
    return matches[0].strip()


def passage(step, view="all"):
    pages = manuscript()
    if step not in pages:
        raise ValueError(f"No such step §{step}. Use --list for the available numbers.")
    if view in ("pause", "reveal") and step not in REVEAL:
        raise ValueError("Prediction stops are available in §2. Use --reading for a proof step.")
    if step not in GUIDE:
        if view in ("reading", "all"):
            return pages[step]
        raise ValueError(f"§{step} has no prepared exercise. Use --reading for the manuscript.")
    if view == "hint":
        return hint(step)

    questions = (HERE / GUIDE[step]).read_text(encoding="utf-8")
    sections = re.findall(rf"^## §{re.escape(step)}\n(.*?)(?=^## |\Z)", questions, re.M | re.S)
    if len(sections) != 1:
        raise ValueError(f"Expected one exercise for §{step}")
    before, number, after = re.split(r"^\[Read page (\d+)\]\([^)]+\)$", sections[0], flags=re.M)
    if view == "question":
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
    parts = (f"## Page {number}", before, page)
    if view == "all":
        parts += (after,)
    return "\n\n".join(part.strip() for part in parts if part.strip())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("step", nargs="?", help="a step number such as 1.2.4 or 2.1")
    views = parser.add_mutually_exclusive_group()
    for name in ("reading", "question", "hint", "pause", "reveal"):
        views.add_argument(f"--{name}", dest="view", action="store_const", const=name,
                           help=f"show only the {name}")
    views.add_argument("--list", action="store_true", help="list steps and prepared exercises")
    args = parser.parse_args()
    if args.list:
        if args.step:
            parser.error("--list takes no step number")
        for key, page in manuscript().items():
            guide = f"  [{GUIDE[key]}]" if key in GUIDE else ""
            print(page.splitlines()[0].lstrip("# ") + guide)
    elif not args.step:
        parser.error("give a step number or use --list")
    else:
        try:
            print(passage(args.step, args.view or "all"))
        except ValueError as error:
            parser.error(str(error))
