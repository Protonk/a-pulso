"""Build the standalone reading copy from A-PULSO.md with Pandoc and XeLaTeX."""

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


SOURCE = Path(__file__).with_name("A-PULSO.md")
EPOCH = "1798243200"


def run(*cmd, data=None, **kwargs):
    result = subprocess.run(cmd, input=data, capture_output=True, **kwargs)
    if result.returncode:
        raise SystemExit((result.stdout[-3200:] + result.stderr).decode(errors="replace"))
    return result.stdout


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
    doc["meta"]["title"] = {"t": "MetaInlines", "c": words[:split + 1]}
    doc["meta"]["subtitle"] = {"t": "MetaInlines", "c": [
        {"t": "RawInline", "c": ["latex", r"\parbox{.50\linewidth}{\centering "]},
        *words[split + 2:], {"t": "RawInline", "c": ["latex", "}"]},
    ]}
    return json.dumps(doc).encode(), title


def reading_copy():
    data, title = manuscript()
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
        return source.with_suffix(".pdf").read_bytes()


if __name__ == "__main__":
    SOURCE.with_suffix(".pdf").write_bytes(reading_copy())
