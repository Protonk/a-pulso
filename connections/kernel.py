"""Replay the Rocq proofs and collect pins, following Dovetail's scripts/connections."""

from hashlib import sha256
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


FLAGS = ("-Q", ".", "Connections")
UNCHECKED = re.compile(
    r"\b(?:Axioms?|Parameters?|Conjectures?|Admitted|Admit|admit|Abort|"
    r"exact_no_check|vm_cast_no_check|native_cast_no_check)\b")
AXIOMS = {
    "Stdlib.Reals.ClassicalDedekindReals.sig_forall_dec",
    "Stdlib.Reals.ClassicalDedekindReals.sig_not_dec",
    "Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep",
    "Stdlib.Logic.Classical_Prop.classic",
}
# Print Assumptions shortens the same names to module.constant.
SHORT = {name.split(".", 2)[2] for name in AXIOMS}


def rocq(work, *args):
    result = subprocess.run(["rocq", *args], cwd=work, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise ValueError(f"rocq {' '.join(args)} failed\n{result.stdout}")
    return result.stdout


def declarations(module, index):
    """Rocq 9.3 indexes names by UTF-8 byte offset. Ignore references and binders."""
    lines = index.splitlines()
    if len(lines) < 2 or not lines[0].startswith("DIGEST ") or lines[1] != "F" + module:
        raise ValueError(f"missing compiler index for {module}")
    objects = {}
    for line in lines[2:]:
        if re.match(r"R\d+:\d+ ", line):
            continue
        entry = re.fullmatch(r"(\w+)\s+(\d+):\d+\s+(\S+)\s+(\S+)", line)
        if not entry:
            raise ValueError(f"inspect {module}.glob entry {line}")
        kind, offset, scope, name = entry.groups()
        if kind in {"binder", "sec", "var", "mod"}:
            continue
        if kind not in {"prf", "def", "ind", "rec", "proj", "constr", "scheme"}:
            raise ValueError(f"unreviewed declaration in {module}.glob, {line}")
        full = f"{module}.{name}" if scope == "<>" else f"{module}.{scope}.{name}"
        if full in objects or not re.fullmatch(r"[\w']+(?:\.[\w']+)*", full):
            raise ValueError(f"invalid or duplicate declaration {full}")
        objects[full] = (kind, int(offset))
    return objects


def statement(source, name, full, objects):
    """The guide's declaration must be the one compiled at this location."""
    matches = list(re.finditer(rf"^(?:Theorem|Lemma) ({re.escape(name)})\b", source, re.M))
    if len(matches) != 1:
        raise ValueError(f"missing or duplicate source declaration for {full}")
    heading = matches[0]
    offset = len(source[:heading.start(1)].encode())
    if objects.get(full) != ("prf", offset):
        raise ValueError(f"no compiled theorem at the reviewed location for {full}")
    text, proof, _ = source[heading.start():].partition("Proof.")
    if not proof or not text.rstrip().endswith(".") or re.search(r"\.\s+\S", text):
        raise ValueError(f"expected a statement followed by Proof. for {full}")
    return text.rstrip()


def assumptions(name, output):
    """Wide printing keeps each dependency on one line."""
    if output.strip() == "Closed under the global context":
        return []
    lines = output.strip().splitlines()
    used = set()
    if len(lines) < 2 or lines[0] != "Axioms:":
        raise ValueError(f"unexpected assumptions for {name}\n{output}")
    for line in lines[1:]:
        entry = re.fullmatch(r"\s*([\w.']+)\s*:\s+\S.*", line)
        if not entry or entry[1] not in SHORT or entry[1] in used:
            raise ValueError(f"review dependencies of {name}\n{output}")
        used.add(entry[1])
    return sorted(used)


def check_context(output):
    """Check imported and generated objects too. Only the two lists are unordered."""
    lines = [s.strip() for s in output.splitlines() if s.strip()]
    start = ["CONTEXT SUMMARY", "===============", "* Theory: Set is predicative",
             "* Theory: Rewrite rules are not allowed", "* Axioms:"]
    safety = ["* Constants/Inductives relying on type-in-type: <none>",
              "* Constants/Inductives relying on unsafe (co)fixpoints: <none>",
              "* Inductives whose positivity is assumed: <none>",
              "* Inductives relying on indices not mattering:"]
    indices = {"Corelib.Init.Logic.eq", "Corelib.Init.Datatypes.eq_true",
               "Stdlib.Logic.EqdepFacts.eq_dep", "Stdlib.btauto.Algebra.null"}
    first = len(start)
    second = first + len(AXIOMS)
    last = second + len(safety)
    if (lines[:first] != start or set(lines[first:second]) != AXIOMS
            or lines[second:last] != safety or set(lines[last:]) != indices
            or len(lines) != last + len(indices)):
        raise ValueError(f"review changed Rocq kernel context\n{output}")


def audit(sources, records):
    """Compile in the supplied order. Attach pins only after successful replay."""
    if not sources or not records:
        raise ValueError("expected Rocq sources and named footnotes")
    with TemporaryDirectory() as directory:
        work = Path(directory)
        objects = {}
        modules = []
        for module, source in sources.items():
            if not re.fullmatch(r"[A-Za-z_]\w*", module) or module == "Audit":
                raise ValueError(f"invalid Rocq module {module}")
            if match := UNCHECKED.search(source):
                raise ValueError(f"unchecked input {match[0]} in {module}.v")
            path = work / f"{module}.v"
            path.write_text(source)
            rocq(work, "compile", "-q", *FLAGS, path.name)
            modules.append(f"Connections.{module}")
            objects.update(declarations(modules[-1], path.with_suffix(".glob").read_text()))

        queries = ["Require " + " ".join(modules) + ".", "Set Printing All.",
                   "Set Printing Width 1000000.", "Set Printing Depth 1000000."]
        for i, full in enumerate(objects):
            queries.append(f'Redirect "dep{i}" Print Assumptions {full}.')
        pins = {}
        for name, record in records.items():
            module = record["module"]
            if module not in sources:
                raise ValueError(f"missing module {module} for {name}")
            full = f"Connections.{module}.{name}"
            text = statement(sources[module], name, full, objects)
            pins[full] = {"statement": text}
            # Include section hypotheses generalized when the section closes.
            queries.append(f'Redirect "type_{name}" Check @{full}.')
        (work / "Audit.v").write_text("\n".join(queries) + "\n")
        rocq(work, "compile", "-q", *FLAGS, "-output-directory", ".", "Audit.v")
        for i, full in enumerate(objects):
            used = assumptions(full, (work / f"dep{i}.out").read_text())
            if full in pins:
                name = full.rsplit(".", 1)[1]
                expanded = (work / f"type_{name}.out").read_text().strip()
                if not expanded or "..." in expanded:
                    raise ValueError(f"missing or truncated type for {full}")
                pins[full].update(assumptions=used, type_sha256=sha256(expanded.encode()).hexdigest())

        check_context(rocq(work, "check", "-silent", "-o", *FLAGS, *modules))
        for full, pin in pins.items():
            records[full.rsplit(".", 1)[1]].update(pin)
        print(f"Rocq checked {len(objects)} declarations and replayed {len(modules)} modules.")
