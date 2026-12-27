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
}
GUIDE = {step: name for name, steps in SEQUENCES.items() for step in steps}


def passage(step):
    questions = (HERE / GUIDE[step]).read_text(encoding="utf-8")
    manuscript = (HERE.parent / "A-PULSO.md").read_text(encoding="utf-8")
    heading = re.escape(step)
    sections = re.findall(rf"^## §{heading}\n(.*?)(?=^## |\Z)", questions, re.M | re.S)
    pages = re.findall(rf"^#### {heading}\. .*?(?=^#{{1,4}} |\Z)", manuscript, re.M | re.S)
    if len(sections) != 1 or len(pages) != 1:
        raise ValueError(f"Expected one exercise and one proof step for §{step}")
    before, number, after = re.split(r"^\[Read page (\d+)\]\([^)]+\)$", sections[0], flags=re.M)
    parts = (f"## Page {number}", before, pages[0], after)
    return "\n\n".join(part.strip() for part in parts if part.strip())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("step", choices=GUIDE)
    print(passage(parser.parse_args().step))
