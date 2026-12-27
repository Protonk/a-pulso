"""Print one onboarding passage with the matching proof step from the manuscript."""

import argparse
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
SEQUENCES = {
    "coasts.md": ("1.2.4", "1.2.5", "1.2.6"),
    "peaks.md": ("1.9.6", "1.9.7", "1.9.8"),
    "windows.md": ("1.9.9", "1.9.10"),
    "history.md": (
        "1.9.11", "1.10.1", "1.10.2", "1.10.3",
        "1.10.4", "1.10.5", "1.10.6", "1.10.7",
    ),
    "centre.md": ("1.12.7",),
}
GUIDE = {step: name for name, steps in SEQUENCES.items() for step in steps}


def hint(step):
    answers = (HERE / "answers.md").read_text(encoding="utf-8")
    pattern = rf"^## §{re.escape(step)}\n\n(\*\*Hint\.\*\* .*?)(?=\n\n|\Z)"
    matches = re.findall(pattern, answers, re.M | re.S)
    if len(matches) != 1:
        raise ValueError(f"Expected one hint for §{step}")
    return matches[0].strip()


def passage(step, view="all"):
    if view == "hint":
        return hint(step)
    questions = (HERE / GUIDE[step]).read_text(encoding="utf-8")
    manuscript = (HERE.parent / "A-PULSO.md").read_text(encoding="utf-8")
    heading = re.escape(step)
    sections = re.findall(rf"^## §{heading}\n(.*?)(?=^## |\Z)", questions, re.M | re.S)
    pages = re.findall(rf"^#### {heading}\. .*?(?=^#{{1,4}} |\Z)", manuscript, re.M | re.S)
    if len(sections) != 1 or len(pages) != 1:
        raise ValueError(f"Expected one exercise and one proof step for §{step}")
    before, number, after = re.split(r"^\[Read page (\d+)\]\([^)]+\)$", sections[0], flags=re.M)
    if view == "question":
        return after.strip()
    parts = (f"## Page {number}", before, pages[0])
    if view == "all":
        parts += (after,)
    return "\n\n".join(part.strip() for part in parts if part.strip())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("step", choices=GUIDE)
    views = parser.add_mutually_exclusive_group()
    for name in ("reading", "question", "hint"):
        views.add_argument(f"--{name}", dest="view", action="store_const", const=name,
                           help=f"show only the {name}")
    args = parser.parse_args()
    print(passage(args.step, args.view or "all"))
