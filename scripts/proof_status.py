#!/usr/bin/env python3
"""Report source-level proof counts; this is not a Lean proof/dependency audit.

Counts named proof declarations and instances under Aim, excluding definitions,
class fields, and anonymous examples. A declaration with sorry/admit is a stub.
Other declarations are candidates for completion, pending a successful build.
The scanner uses the same declaration boundaries as check_conventions.py; it
is a text heuristic, not a Lean parser. Build errors and transitive sorry
dependencies must be checked separately.
"""
import argparse
from collections import defaultdict
import re
import subprocess

from check_conventions import DECL_RE, REPO, lean_files, strip_comments

COUNTED = {"theorem", "lemma", "proposition", "corollary", "instance",
           "exercise", "named_exercise", "counterexample"}


def count_source(source):
    code = strip_comments(source)
    declarations = list(DECL_RE.finditer(code))
    counts = [0, 0]
    for i, declaration in enumerate(declarations):
        if declaration.group(1) not in COUNTED:
            continue
        end = declarations[i + 1].start() if i + 1 < len(declarations) else len(code)
        body = code[declaration.start():end]
        counts[bool(re.search(r"\b(?:sorry|admit)\b", body))] += 1
    return counts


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

    groups = defaultdict(lambda: [0, 0])
    for path in lean_files("Aim"):
        parts = path.split("/")
        if len(parts) < 3 or (args.folder and parts[1] != args.folder):
            continue
        counts = count_source((REPO / path).read_text(encoding="utf-8-sig"))
        key = path if args.files else parts[1]
        for i in range(2):
            groups[key][i] += counts[i]

    print("Source counts: no-hole declarations require build verification; dependencies are not audited.")
    print("| Area | No sorry/admit | With sorry/admit | Total | No-hole % |")
    print("|---|---:|---:|---:|---:|")
    total = [0, 0]
    for key, counts in sorted(groups.items()):
        size = sum(counts)
        pct = f"{100 * counts[0] / size:.1f}%" if size else "N/A"
        print(f"| {key} | {counts[0]} | {counts[1]} | {size} | {pct} |")
        for i in range(2):
            total[i] += counts[i]
    size = sum(total)
    pct = f"{100 * total[0] / size:.1f}%" if size else "N/A"
    print(f"| Total | {total[0]} | {total[1]} | {size} | {pct} |")


if __name__ == "__main__":
    main()
