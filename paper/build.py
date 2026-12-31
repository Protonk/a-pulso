"""Build the standalone reading copy from A-PULSO.md with Pandoc, XeLaTeX and Poppler."""

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


sys.path.insert(0, str(Path(__file__).resolve().parent))
import addresses
sys.path.insert(0, str(addresses.HERE.parent / "index"))
from catalogue import Index
import print_index

SOURCE = addresses.SOURCE
EPOCH = "1798243200"

# Each of these steps continues the preceding step on the same page.
# Keep the two headings, link targets and entries in Check.lean distinct.
CONTINUATIONS = {
    "1.1.5",
    "1.2.2", "1.2.6",
    "1.3.3", "1.3.5", "1.3.9", "1.3.11", "1.3.13", "1.3.15", "1.3.19",
    "1.4.3",
    "1.5.7",
    "1.6.3", "1.6.5", "1.6.13", "1.6.15", "1.6.18",
    "1.7.12", "1.7.17",
    "1.8.2", "1.8.10", "1.8.15",
    "1.9.3", "1.9.7", "1.9.13", "1.9.15", "1.9.18", "1.9.21", "1.9.24", "1.9.26", "1.9.30",
    "1.10.4", "1.10.7", "1.10.9",
    "1.11.5", "1.11.7", "1.11.11",
    "1.13.5", "1.13.8", "1.13.10", "1.13.12",
    "1.14.7", "1.14.9",
    "1.15.8",
    "1.16.8",
    "1.17.4", "1.17.7",
    "1.19.3", "1.19.6", "1.19.16", "1.19.19",
    "1.20.13", "1.20.15",
    "1.28.2", "1.28.4", "1.28.6", "1.28.8",
}


def run(*cmd, data=None, **kwargs):
    result = subprocess.run(cmd, input=data, capture_output=True, **kwargs)
    if result.returncode:
        raise SystemExit((result.stdout[-3200:] + result.stderr).decode(errors="replace"))
    return result.stdout


def numbered_pages(blocks, book):
    """Use permanent destinations even when the display numbers change. Group titles sit with step one."""
    laid_out, pages, labels = [], [], {}
    next_number = {(): 0}
    group = None
    current, previous = (), None
    for block in blocks:
        if group is not None and block["t"] != "Header":
            raise ValueError(f"Put the first step immediately after {group}")
        if block["t"] == "Header":
            level, attrs, words = block["c"]
            number = words[0].get("c", "")
            if current == (1, 6, 3):
                laid_out.append({"t": "RawBlock", "c": ["latex", r"\par\endgroup"]})
            if not re.fullmatch(r"(?:\d+\.){1,3}", number) or len(words) < 3:
                raise ValueError(f"Expected a numbered heading, got {number!r}")
            key = number[:-1]
            parts = tuple(map(int, key.split(".")))
            parent = parts[:-1]
            if key in labels or ".".join(map(str, parts)) != key:
                raise ValueError(f"Duplicate or noncanonical heading {number}")
            if (level != len(parts) + 1 or parts[-1] != next_number.get(parent)
                    or (parent and parts[:-1] != current[:len(parent)])):
                raise ValueError(f"Out of sequence or wrong heading level at {number}")
            if len(current) == 3 and previous == "Header":
                raise ValueError(f"Empty proof step {current}")
            if len(parts) == 3 and parts[0] != 1:
                raise ValueError(f"Proof step outside §1 at {number}")
            next_number[parent] += 1
            next_number[parts] = 1
            if group and parent != group:
                raise ValueError(f"Missing first step under {group}")
            current = parts
            group = parts if len(parts) == 2 and parts[0] == 1 else None
            # Only a later step in the same proof group can share a page.
            if key in CONTINUATIONS:
                if len(parts) != 3 or parts[-1] == 1:
                    raise ValueError(f"No preceding proof step for §{key}")
            elif len(parts) == 1 or group or parts[-1] > 1:
                if key == "1.1":
                    laid_out.append({"t": "RawBlock", "c": ["latex", r"\par\endgroup"]})
                if pages:
                    laid_out.append({"t": "RawBlock", "c": ["latex", r"\clearpage"]})
                pages.append([])
            pages[-1].append(number)
            labels[key] = len(pages)
            block["c"][0] = level - 1
            attrs[0] = "s-" + key.replace(".", "-")
            words.insert(0, {"t": "RawInline", "c": ["latex",
                r"\texorpdfstring{\protect\hypertarget{ap-" + book[key].key + "}{}}{}"]})
            # Keep the midpoint rule, its note and the first use on one page.
            if key == "1.6.2":
                laid_out.append({"t": "RawBlock", "c": [
                    "latex", r"\begingroup\setlength{\parskip}{0.24em}"]})
        laid_out.append(block)
        # Give the proof map closer paragraph spacing on its own page.
        if block["t"] == "Header" and key == "1":
            laid_out.append({"t": "RawBlock", "c": [
                "latex", r"\begingroup\setlength{\parskip}{0.05em}"]})
        previous = block["t"]
    if next_number[()] != 5 or next_number.get((1,), 0) <= 1 or group:
        raise ValueError("Expected §§0–4 with numbered proof steps in §1")
    if missing := CONTINUATIONS - labels.keys():
        raise ValueError(f"Missing shared-page steps: {sorted(missing)}")
    return laid_out, pages, labels


def references(blocks, labels, book, index_start):
    """Link prose references without interpreting mathematical or program text."""
    def link(target):
        if target not in labels:
            raise ValueError(f"Missing reference to §{target}")
        return r"\hyperlink{ap-" + book[target].key + r"}{\S" + target + "}"

    def visit(item):
        if isinstance(item, list):
            for child in item:
                visit(child)
        elif isinstance(item, dict):
            if item.get("t") == "Str" and "§" in item["c"]:
                pieces = re.split(r"(§\d+(?:\.\d+)*)", item["c"])
                item.update(t="Span", c=[["", [], []], [
                    {"t": "RawInline", "c": ["latex", link(s[1:])]}
                    if i % 2 else {"t": "Str", "c": s}
                    for i, s in enumerate(pieces) if s]])
            else:
                visit(item.get("c"))

    opening = False
    for block in blocks:
        if block["t"] == "Header":
            opening = block["c"][1][0] in {"s-0", "s-1"}
        # A directory entry in the introduction or the proof map starts with §.
        entry = None
        if opening and block["t"] == "Para" and block["c"][0]["t"] == "Str":
            entry = re.fullmatch(r"§(\d+(?:\.\d+)?)", block["c"][0]["c"])
            if entry:
                block["c"].append({"t": "RawInline", "c": [
                    "latex", r"\nobreak\dotfill\hyperlink{ap-" + book[entry[1]].key
                    + "}{" + str(labels[entry[1]]) + "}"]})
        visit(block)
        if opening and block["t"] == "Para" and entry and entry[1] == "4":
            block["c"].append({"t": "RawInline", "c": [
                "latex", r"\par\hyperlink{subject-index}{Subject index}\nobreak\dotfill"
                r"\hyperlink{subject-index}{" + str(index_start) + "}"]})


def check_pages(pdf, pages):
    """Check the printed folios and proof numbers before replacing the PDF."""
    actual = run("pdftotext", "-layout", "-", "-", data=pdf).decode().rstrip().split("\f")
    errors = []
    book = addresses.read()
    expected = {book[t[:-1]].key: n for n, row in enumerate(pages, 1) for t in row}
    dest = run("pdfinfo", "-dests", "-", data=pdf).decode()
    found = re.findall(r'^\s*(\d+) .* "ap-([^"]+)"$', dest, re.M)
    if len(found) != len(expected) or {key: int(n) for n, key in found} != expected:
        errors.append("Check named passage destinations")
    for n, (titles, text) in enumerate(zip(pages, actual), 1):
        if not text.strip() or text.strip().splitlines()[-1].strip() != str(n):
            errors.append(f"Missing folio {n}")
        for title in titles:
            if not re.search(r"^\s*" + re.escape(title) + r"\s+", text, re.M):
                errors.append(f"Expected {title} on page {n}")
        if re.findall(r"^\s*(1\.\d+\.\d+\.)\s+", text, re.M) != [
                x for x in titles if x.count(".") == 3]:
            errors.append(f"Unexpected proof step on page {n}")
    if len(actual) != len(pages) or errors:
        raise ValueError(f"Expected {len(pages)} pages, found {len(actual)}. "
                         + ". ".join(errors[:4]))
    steps = sum(title.count(".") == 3 for page in pages for title in page)
    proof_pages = sum(any(title.count(".") == 3 for title in page) for page in pages)
    print(f"Checked {steps} proof steps on {proof_pages} pages, {len(pages)} pages in all.")


def manuscript():
    doc = json.loads(run("pandoc", "--from=markdown", "--to=json", "--fail-if-warnings",
                         data=SOURCE.read_bytes()))
    heading = doc["blocks"].pop(0)
    if heading["t"] != "Header" or heading["c"][0] != 1:
        raise ValueError("The article must start with its title")
    words = heading["c"][2]
    title = "".join(word["c"] if word["t"] == "Str" else " " for word in words)
    split = next(i for i, word in enumerate(words)
                 if word["t"] == "Str" and word["c"].endswith(":"))
    doc["meta"]["subtitle"] = {"t": "MetaInlines", "c": [
        {"t": "RawInline", "c": ["latex", r"\parbox{.50\linewidth}{\centering "]},
        *words[split + 2:], {"t": "RawInline", "c": ["latex", "}"]},
    ]}
    doc["meta"]["title"] = {"t": "MetaInlines", "c": words[:split + 1]}
    book = addresses.read()
    addresses.lean_guide(book)
    doc["blocks"], pages, labels = numbered_pages(doc["blocks"], book)
    references(doc["blocks"], labels, book, len(pages) + 1)
    data = Index(book)
    data.verify()
    subjects = print_index.layout(data)
    doc["blocks"].append({"t": "RawBlock", "c": ["latex", print_index.render(subjects)]})
    pages.extend([] for _ in subjects)
    return json.dumps(doc).encode(), title, pages


def reading_copy():
    data, title, pages = manuscript()
    layout = [
        "-V", r"header-includes=\makeatletter\renewcommand{\@maketitle}{"
              r"\begin{center}{\LARGE\@title\par}\end{center}\vspace{.5em}}\makeatother",
    ]
    identity = sha256(data + " ".join(layout).encode()).hexdigest()[:32]
    latex = run(
        "pandoc", "--from=json", "--to=latex", "--standalone", "--pdf-engine=xelatex",
        "--fail-if-warnings", "-V", "papersize=letter", "-V", "geometry=margin=0.85in",
        "-V", "fontsize=11pt", "-V", r"header-includes=\usepackage{float}",
        "-V", "monofont=DejaVuSansMono.ttf",
        "-V", "monofontoptions=Scale=0.85,BoldFont=DejaVuSansMono-Bold.ttf,"
              "ItalicFont=DejaVuSansMono-Oblique.ttf,BoldItalicFont=DejaVuSansMono-BoldOblique.ttf",
        "-V", "colorlinks=true", "-V", "urlcolor=blue", "-V", "linkcolor=blue",
        "-V", "filecolor=blue", "-V", f"title-meta={title}",
        "-V", f"pdf-trailer-id=<{identity}> <{identity}>", *layout, data=data,
    )
    env = {**os.environ, "SOURCE_DATE_EPOCH": EPOCH, "FORCE_SOURCE_DATE": "1", "TZ": "UTC"}
    with TemporaryDirectory() as directory:
        source = Path(directory) / f"paper-{identity}.tex"
        source.write_bytes(latex)
        for _ in range(2):
            run("xelatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode",
                source.name, cwd=directory, env=env)
        log = source.with_suffix(".log").read_text(errors="replace")
        issues = re.findall(r"^(?:Overfull|Missing character|LaTeX Warning|Package .* Warning).*",
                            log, re.MULTILINE)
        if issues:
            lines = latex.decode().splitlines()
            for issue in issues:
                print(issue)
                match = re.search(r"lines? (\d+)", issue)
                if match:
                    line = int(match[1]) - 1
                    print("\n".join(lines[line:line + 3]))
            raise SystemExit("Check the typesetting diagnostics above.")
        pdf = source.with_suffix(".pdf").read_bytes()
        check_pages(pdf, pages)
        return pdf


if __name__ == "__main__":
    SOURCE.with_suffix(".pdf").write_bytes(reading_copy())
