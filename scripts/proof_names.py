#!/usr/bin/env python3
"""List the names in proofs that do not say what they stand for (STYLE-001).

    python scripts/proof_names.py                    the worklist, by file
    python scripts/proof_names.py Aim/A.lean         each place in one file
    python scripts/proof_names.py --compare OLD NEW  only names may differ

The naming style. A name reads as the fact itself, in the words that Lean's
lemma names use:

    x_mem_S              x ∈ S
    S_subset_T           S ⊆ T
    x_mem_union          x is in the union
    each_Fi_subset_T     for each i, F i ⊆ T
    i_mem_J_and_x_mem_Fi           i ∈ J and x ∈ F i
    x_mem_T_of_mem_union           if x is in the union, then x ∈ T

Reported: a repeated letter (`gg`, `hh`), `hans`, a number in place of a
meaning (`h1`), and a `have` that takes over the name of a fact it uses
(`have hx := hx i`), because one name then has two meanings; `heq` is allowed. The search is by
text: it finds candidates, and a person decides. Nothing here is enforced.
"""

import collections
import pathlib
import re
import sys

REPO = pathlib.Path(__file__).resolve().parent.parent
NAME = r"[^\W\d][\w'₀-₉]*"
WEAK = re.compile(r"(?:([a-z])\1+|hans\w*|h[₀-₉\d]+)'*", re.I)
BINDERS = [re.compile(p) for p in (
    r"\bhave\s+(" + NAME + r")",
    r"\b(?:intro|intros|rintro)\s+([^\n;]+)",
    r"\bobtain\s+(⟨[^\n]*?⟩)\s*:=",
)]
REUSED = re.compile(r"\bhave\s+(" + NAME + r")\s*(?::[^=\n]*)?:=([^\n]*)")


def strip_comments(code):
    blank = lambda m: re.sub(r"[^\n]", " ", m.group())
    return re.sub(r"--[^\n]*", blank, re.sub(r"/-.*?-/", blank, code, flags=re.S))


def findings(path):
    """The pairs (line, message) for one file."""
    code = strip_comments(path.read_text(encoding="utf-8"))
    found = set()
    for number, line in enumerate(code.splitlines(), 1):
        for binder in BINDERS:
            for match in binder.finditer(line):
                for name in re.findall(NAME, match.group(1)):
                    if WEAK.fullmatch(name):
                        found.add((number, f"`{name}` does not say what it stands for"))
        for match in REUSED.finditer(line):
            if match.group(1) != "heq" and match.group(1) in re.findall(NAME, match.group(2)):
                found.add((number, f"`{match.group(1)}` is used again for a new fact"))
    return sorted(found)


def compare(old, new):
    """Check that two versions of a file differ in identifiers only."""
    tokens = lambda p: re.findall(NAME + r"|\S", pathlib.Path(p).read_text(encoding="utf-8"))
    a, b = tokens(old), tokens(new)
    if len(a) != len(b):
        sys.exit(f"FAIL: {len(a)} tokens before, {len(b)} after")
    changed = collections.Counter((x, y) for x, y in zip(a, b) if x != y)
    for x, y in changed:
        if not (re.fullmatch(NAME, x) and re.fullmatch(NAME, y)):
            sys.exit(f"FAIL: `{x}` became `{y}`")
    for (x, y), count in changed.items():
        print(f"{x} -> {y} ({count})")
    print("PASS: only names differ")


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    args = sys.argv[1:]
    if args[:1] == ["--compare"] and len(args) == 3:
        return compare(*args[1:])
    if args:
        for arg in args:
            for number, message in findings(pathlib.Path(arg)):
                print(f"{arg}:{number}: {message}")
        return
    rows = {p.relative_to(REPO).as_posix(): len(findings(p)) for p in (REPO / "Aim").rglob("*.lean")
            if p.parent.name != "Common"}
    for path, count in sorted(rows.items(), key=lambda row: (-row[1], row[0])):
        if count:
            print(f"{count:4}  {path}")
    print(f"{sum(rows.values())} places in {sum(1 for c in rows.values() if c)} files")


if __name__ == "__main__":
    main()
