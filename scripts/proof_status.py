#!/usr/bin/env python3
"""Report source-level proof counts; this is not a Lean proof/dependency audit.

Counts named proof declarations under Aim, excluding definitions, class
fields, and anonymous examples. A declaration with sorry/admit is a stub.
Other declarations are candidates for completion, pending a successful build.

Instances are counted apart. An instance with sorry/admit is a stub and is in
the counts. An instance without one is in its own column and in neither the
total nor the percentage: most instances supply an operation or bundle a
structure and prove nothing, and a text scan cannot tell which ones do. The
count as it was before 20 December 2026, when every instance was in the
total, is each count plus the instance column.

The scanner uses the same declaration boundaries as check_conventions.py; it
is a text heuristic, not a Lean parser. Build errors and transitive sorry
dependencies must be checked separately.
"""
import argparse
from collections import defaultdict
import re
import subprocess

from check_conventions import DECL_RE, REPO, lean_files, strip_comments

PROOFS = {"theorem", "lemma", "proposition", "corollary",
          "exercise", "named_exercise", "counterexample"}

NO_HOLE, HOLE, INSTANCE_NO_HOLE = range(3)


def count_source(source):
    """Return [declarations without a hole, declarations with a hole,
    instances without a hole]. An instance with a hole is in the second."""
    code = strip_comments(source)
    declarations = list(DECL_RE.finditer(code))
    counts = [0, 0, 0]
    for i, declaration in enumerate(declarations):
        kind = declaration.group(1)
        if kind not in PROOFS and kind != "instance":
            continue
        end = declarations[i + 1].start() if i + 1 < len(declarations) else len(code)
        body = code[declaration.start():end]
        if re.search(r"\b(?:sorry|admit)\b", body):
            counts[HOLE] += 1
        elif kind == "instance":
            counts[INSTANCE_NO_HOLE] += 1
        else:
            counts[NO_HOLE] += 1
    return counts


def row(name, counts):
    size = counts[NO_HOLE] + counts[HOLE]
    pct = f"{100 * counts[NO_HOLE] / size:.1f}%" if size else "N/A"
    return (f"| {name} | {counts[NO_HOLE]} | {counts[HOLE]} | {size} | {pct} "
            f"| {counts[INSTANCE_NO_HOLE]} |")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--folder", help="Restrict to a top-level Aim folder, e.g. SetTheory")
    parser.add_argument("--files", action="store_true", help="Show individual files")
    parser.add_argument("--build", action="store_true", help="Run lake build before counting")
    args = parser.parse_args()
    if args.folder and ("/" in args.folder or "\\" in args.folder or
                        not (REPO / "Aim" / args.folder).is_dir()):
        parser.error("--folder must name an existing top-level Aim folder")
    if args.build:
        result = subprocess.run(["lake", "build"], cwd=REPO)
        if result.returncode:
            raise SystemExit(result.returncode)

    groups = defaultdict(lambda: [0, 0, 0])
    for path in lean_files("Aim"):
        parts = path.split("/")
        if len(parts) < 3 or (args.folder and parts[1] != args.folder):
            continue
        counts = count_source((REPO / path).read_text(encoding="utf-8-sig"))
        key = path if args.files else parts[1]
        for i in range(3):
            groups[key][i] += counts[i]

    print("Source counts: no-hole declarations require build verification; dependencies are not audited.")
    print("Instances without sorry/admit are in the last column only, outside the total and the percentage.")
    print("| Area | No sorry/admit | With sorry/admit | Total | No-hole % | Instances, no sorry/admit |")
    print("|---|---:|---:|---:|---:|---:|")
    total = [0, 0, 0]
    for key, counts in sorted(groups.items()):
        print(row(key, counts))
        for i in range(3):
            total[i] += counts[i]
    print(row("Total", total))


if __name__ == "__main__":
    main()
