"""Two columns in reading order. Every link has a matching printed label."""

from dataclasses import dataclass
import re
import textwrap
from catalogue import alphabet

CAPACITY = 53


@dataclass(frozen=True)
class Row:
    text: str
    kind: str
    label: str = ""
    destination: str = ""


def target(heading):
    return "subject-" + alphabet(heading)


def wrap(s):
    # Reserve a fixed right margin for a section number on the final line.
    # Long entries break between words. TeX checks the actual widths.
    def width(t):
        return sum(2.8 if c in "iljt.,'’" else 3.4 if c in " f()r" else
                   4.2 if c in "eszc" else 8.5 if c in "mwMW" else
                   7.6 if c.isupper() else 5.3 for c in t)
    if width(s) <= 181:
        return [s]
    words = s.split()
    choices = [(a, b) for i in range(1, len(words))
               for a, b in [(" ".join(words[:i]), " ".join(words[i:]))]
               if width(a) <= 220 and width(b) <= 173]
    if choices:
        return list(min(choices, key=lambda pair: abs(width(pair[0])-width(pair[1])-43)))
    return textwrap.wrap(s, 30)


def groups(data, heading):
    if heading in data.alias:
        other = data.alias[heading]
        yield [Row("See", "see", other, target(other))]
        return
    for c in data.heads[heading]:
        lines = wrap(c.sense)
        rows = [Row(s, "first" if i == 0 else "next") for i, s in enumerate(lines[:-1])]
        rows.append(Row(lines[-1], "next" if rows else "first",
                        "§" + data.steps[c.key].number, "ap-" + c.key))
        yield rows
    for other in data.related(heading):
        yield [Row("See also", "see", other, target(other))]


def columns(data, capacity):
    """Keep a complete entry and its caption together across column breaks."""
    cols = [[]]
    if len({target(h) for h in data.names}) != len(data.names):
        raise ValueError("ambiguous subject destination")
    for heading in data.names:
        items = list(groups(data, heading))
        needed = 1 + sum(map(len, items))
        col = cols[-1]
        if col and len(col) + 1 + min(needed, 6) > capacity:
            col = []
            cols.append(col)
        if col:
            col.append(Row("", "space"))
        col.append(Row(heading, "heading"))
        for group in items:
            if len(col) + len(group) > capacity:
                col = [Row(heading, "continued")]
                cols.append(col)
            col.extend(group)
    return cols


def layout(data):
    cols = columns(data, CAPACITY)
    page_count = (len(cols) + 1) // 2
    # Spread the last page across both columns without adding a page.
    for capacity in range(CAPACITY-1, CAPACITY-5, -1):
        candidate = columns(data, capacity)
        if len(candidate) > 2 * page_count:
            break
        cols = candidate
    if len(cols) % 2:
        cols.append([])
    return list(zip(cols[::2], cols[1::2]))


def escape(text):
    return re.sub(r"([#%&$_{}])", r"\\\1", text)


def latex(row):
    s = escape(row.text)
    if row.kind == "heading":
        body = r"\hypertarget{" + target(row.text) + r"}{}\bfseries " + s
    elif row.kind == "continued":
        body = r"\textbf{" + s + r"} \textit{(continued)}"
    elif row.kind == "space":
        body = ""
    else:
        body = (r"\hskip 14pt\relax " if row.kind == "next" else r"\hskip 7pt\relax ")
        if row.kind == "see":
            body += r"\textit{" + s + r"}\enspace "
        else:
            body += s + r"\hfill "
        if row.destination:
            body += r"\hyperlink{" + row.destination + "}{" + escape(row.label) + "}"
    return r"\hbox to\hsize{\vrule height8.8pt depth3pt width0pt\relax " + body + r"\hfil}"


def column(rows):
    return "\n".join([r"\vtop{\hsize=.478\linewidth\offinterlineskip",
                      *(latex(r) for r in rows), "}"])


def render(pages):
    out = [r"\clearpage\begingroup\setlength{\parskip}{0pt}",
           r"\pdfbookmark[1]{Subject index}{subjects}\hypertarget{subject-index}{}"]
    letters = {}
    for pair in pages:
        for col in pair:
            for row in col:
                if row.kind == "heading":
                    letters.setdefault(alphabet(row.text)[0].upper(), target(row.text))
    nav = r"\hspace{3pt}".join(r"\hyperlink{" + key + "}{" + ch + "}"
                               for ch, key in letters.items())
    for i, (left, right) in enumerate(pages):
        if i:
            out.append(r"\clearpage")
        first = left[0].text
        last = next(row.text for row in reversed(right or left)
                    if row.kind in {"heading", "continued"})
        # A single word is enough on leaves devoted to one long heading.
        start, end = first.split()[0], last.split()[0]
        running = start if start == end else start + " – " + end
        if len(running) > 27:
            running = first[:5] + " – " + last[:5]
        title = (r"\hyperlink{subject-index}{Subject index}" if i else "Subject index")
        out += [r"\noindent\hbox to\linewidth{\large\bfseries " + title +
                r"\hfill\normalfont\footnotesize " + nav + r"\hfill\small " +
                escape(running) + r"}\par",
                r"\vskip 4pt\hrule\vskip 8pt",
                r"\noindent\hbox to\linewidth{\fontsize{9.4}{11.8}\selectfont",
                column(left) + r"\hfill" + column(right) + r"}\par"]
    out.append(r"\endgroup")
    return "\n".join(out)
