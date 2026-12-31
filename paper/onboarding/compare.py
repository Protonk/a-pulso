"""Freeze separate, ordered messages for the paired comparison in comparison.md."""

import argparse
from hashlib import sha256
import subprocess
import re

import step


BASE = "28cb2144f168d501e00901691b91caf44f3b2d79"
LOCAL = step.HERE / "local"
OPEN = """Work from the passages I send, without using tools, files or search.
Keep your earlier answers when you revise them. Point out any premise
you need from elsewhere. I will send one passage or question at a time."""
READ = "Choose one line. What can you infer, and which premise licenses the inference?"
PREDICT = "Give your prediction, a reason and a measurement that could change your mind."


def git(*args):
    return subprocess.check_output(["git", *args], cwd=step.HERE, encoding="utf-8")


def baseline(path):
    return git("show", f"{BASE}:paper/{path}")


def previous_question(key):
    return step.exercise(key, baseline("onboarding/" + step.GUIDE[key]), historical=True)[2].strip()


def routes():
    pages = step.manuscript()
    old = step.manuscript(baseline("A-PULSO.md"))

    def reading(key, source=pages, intro=True):
        before = step.exercise(key)[0].strip() if intro else ""
        return "\n\n".join(part for part in (before, source[key], READ) if part)

    def question(key):
        return step.passage(key, "question", pages)

    # Each tuple is (comparison, revision). Plain strings go to both readers.
    def change_text(key):
        return reading(key, old), reading(key)

    def change_question(key):
        return previous_question(key), question(key)

    def add_intro(key):
        return reading(key, intro=False), reading(key)

    yield "Dates", [
        reading("1.6.4"), question("1.6.4"), change_text("1.6.5"), question("1.6.5"),
        r"""Fix $H,R$. At even widths the edit is at $H$, at odd widths
it is at $H-H/(n+2)$. Which widths permit an exact answer? Give one
positive accuracy that fails throughout the other subsequence.
What happens to the separation bound along that subsequence?
Explain what fits in the available time and which wait estimate you use."""
    ]
    yield "Threshold", [
        reading("1.12.7"), change_question("1.12.7"),
        """Each stable test has a threshold uniform over states and dates.
A colleague says a common threshold for all tests needs an extra
assumption. Is the claim true? Give a proof or a counterexample.
Use only the form of the replies and the distance on the state space.""",
        reading("1.12.8"), change_question("1.12.8"),
        r"""Replace the observation cutoffs $\lambda$ by nonnegative
$R_\lambda\to\infty$ which need not increase monotonically.
What survives for the unforced infimum and for the individual
forced infima? Give complete records and check the hypotheses."""
    ]
    yield "Rise", [
        reading("1.13.7"), question("1.13.7"), change_text("1.13.8"),
        previous_question("1.13.8"), reading("1.13.9"), question("1.13.9"),
        r"""Move the observation to $H-2/N^2$. Keep the low threshold
$N/32768$. Choose an integer for restart. Find a low reading on
the changed interval and prove that the rise still exceeds a fixed
positive multiple of $N$ for all large $N$. Where can you count
the rows? Can a straight line have right derivative strictly above
its secant slope?"""
    ]
    yield "Removal", [
        reading("1.20.1"), change_question("1.20.1"),
        r"""A new meter saves $g_0+5g_2+a g_1$ with a fixed real $a$,
one copy of each gain. Which $a$ hide the sign? Give both readings.""",
        reading("1.20.2"), question("1.20.2")
    ]
    yield "Disc", [
        add_intro("1.20.13"), question("1.20.13"), reading("1.20.14"),
        question("1.20.14"), reading("1.20.15"), question("1.20.15"),
        r"""Restart at $t-R/2$ instead. Give sufficient restrictions
on $R$ and explain why the limit still identifies the actual coast.
Does the bound at $\eta m=1/4$ prove divergence?"""
    ]
    yield "Zeros", [
        reading("1.20.16"), question("1.20.16"), reading("1.20.17"),
        change_question("1.20.17"),
        r"""The scales are chosen after the tolerance but must each
be strictly below a positive finite envelope fixed in advance.
Does the observer now defeat every tolerance? Who gets to choose the date?"""
    ]
    yield "Window", [
        reading("1.20.18"), question("1.20.18"), reading("1.20.19"),
        question("1.20.19"), add_intro("1.20.20"), question("1.20.20"),
        r"""Take $m=\lfloor c\sqrt N\rfloor$ with fixed $c>0$.
You are given $Y(s)\le K\sqrt N$ only at the visit. Can you
invoke the shorter window argument? State exactly what is missing.
Would a single key chosen before the list suffice?"""
    ]
    pause = step.passage("2.8", "pause", pages).split("\n\n", 1)[1]
    prediction = pause + "\n\n" + PREDICT
    criterion = "\nWhat will count as still halfway?"
    reveal = step.passage("2.8", "reveal", pages)
    yield "Pool", [
        (prediction.replace(criterion, "", 1), prediction),
        reveal + "\n\nWhat is your verdict on your prediction? Give your reason.",
        question("2.8"),
        """A replay keeps the moving tips but drops the loose speck
and skips drawing every second frame. Can the next drawn midpoint
be recovered? What extra data or calculation would be needed to
recover the speck's position?"""
    ]


def packets(size):
    for index, (route, messages) in enumerate(routes()):
        if 2 * index >= size:
            break
        variants = [item for item in messages if isinstance(item, tuple)]
        if not variants or any(a == b for a, b in variants):
            raise ValueError(f"Missing contrast on {route}")
        for slot in range(2):
            # Alternate delivery order. Only the host key identifies the variant.
            revised = (slot + index) % 2
            reader = f"{2*index + slot + 1:02d}"
            texts = [item[revised] if isinstance(item, tuple) else item for item in messages]
            # Preserve the visible text without revealing a route out of the packet.
            texts = [re.sub(r"\[([^\]]+)\]\(https?://[^\s)]+\)", r"\1", t) for t in texts]
            texts[0] = OPEN + "\n\n" + texts[0]
            yield reader, route, ("comparison", "revision")[revised], texts


def prepare(size, write):
    revision = git("rev-parse", "HEAD").strip()
    batch = list(packets(size))
    if len(batch) != size:
        raise ValueError("Missing reader")
    files = {}
    key = [f"Revision {revision}", f"Earlier passages {BASE}", ""]
    for reader, route, arm, messages in batch:
        key.append(f"{reader} {route} {arm}")
        log = [f"# Reader {reader}", "", "Model, effort and inherited guidance", ""]
        for i, message in enumerate(messages, 1):
            if not message.strip() or "**Hint." in message or "](http" in message:
                raise ValueError(f"Check {route} message {i}")
            path = f"{reader}/{i:02d}.md"
            files[path] = message.strip() + "\n"
            digest = sha256(files[path].encode("utf-8")).hexdigest()
            log += [f"## {path}", "", f"SHA-256 {digest}", "",
                    "First reply verbatim", "", "Further material, help and revisions in order", ""]
        log += ["## After the independent attempts", "", "Claim exchanged and response", "",
                "Supported inference, remaining uncertainty and next test", ""]
        files[f"records/{reader}.md"] = "\n".join(log)
    count = len(files) - size
    print(f"Checked {size} readers in {size//2} pairs with {count} separate messages.")
    if write:
        if git("status", "--porcelain", "--", "..").strip():
            raise ValueError("Commit paper changes first so the recorded revision identifies the readings.")
        directory = LOCAL / f"comparison-{revision[:12]}-{size}"
        if directory.exists():
            raise ValueError(f"Keep the existing sitting at {directory}.")
        directory.mkdir(mode=0o700, parents=True)
        files["host.md"] = "\n".join(key) + "\n"
        for name, text in files.items():
            path = directory / name
            path.parent.mkdir(exist_ok=True)
            path.write_text(text, encoding="utf-8")
        print(directory)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--readers", type=int, choices=(12, 14, 16), default=16)
    parser.add_argument("--write", action="store_true", help="create a new private sitting")
    args = parser.parse_args()
    try:
        prepare(args.readers, args.write)
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.error(str(error))
