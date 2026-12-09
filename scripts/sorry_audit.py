#!/usr/bin/env python3
"""List the proved theorems and instances that rest on an open proof.

`proof_status.py` counts, from the text of each file, the declarations that
write `sorry`. It cannot say whether a declaration with no `sorry` of its own
cites one that has. This script asks Lean, from the compiled project
(`scripts/SorryAudit.lean`), and reports

  1. how many theorems and instances have a `sorry` of their own, how many
     have none but depend on a declaration that has, and how many depend on
     none;
  2. each theorem or instance of the second kind, with the open proofs it
     rests on;
  3. the open proofs, ordered by how many theorems and instances rest on them;
  4. any `sorry` that stands for a value or is part of a statement, which is
     a mistake and not a learner proof.

It builds first (`lake build` does nothing when the build is up to date) and
stops if the build fails. With `--module`, it builds and reads only the named
modules and what they import, for use while another file does not compile.

What is exact and what is a text match:

  * Which declarations have a `sorry` and what each depends on is asked of
    Lean. It is what `#print axioms` follows, with the open proofs named.
  * An instance made by `deriving` is recognised by the word `deriving` at its
    line in the source, and is left out of the counts.

Not seen: an `example`, and so an `exercise` or a `counterexample`, because it
leaves no declaration behind; the files under `tests/`; and `validation/`.
The totals are therefore not those of `proof_status.py`, which counts what is
written under a keyword.

This is a report, not a rule: the exit status is 0 unless `--strict`.
"""
import argparse
from collections import defaultdict
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile

from check_conventions import REPO

SCRIPT = "scripts/SorryAudit.lean"
PROVABLE = ("theorem", "instance")


def ask_lean(modules):
    """The lines `scripts/SorryAudit.lean` writes, as objects."""
    with tempfile.TemporaryDirectory() as folder:
        out = pathlib.Path(folder) / "sorry.jsonl"
        script = REPO / SCRIPT
        if modules:
            # The same script, importing the named modules in place of `Aim`.
            source = script.read_text(encoding="utf-8")
            imports = "\n".join(f"import {module}" for module in modules)
            changed = re.sub(r"^import Aim$", imports, source, count=1, flags=re.M)
            if changed == source:
                raise SystemExit(f"{SCRIPT} has no line `import Aim` to replace.")
            script = pathlib.Path(folder) / "SorryAudit.lean"
            script.write_text(changed, encoding="utf-8", newline="\n")
        result = subprocess.run(["lake", "env", "lean", str(script)], cwd=REPO,
                                env={**os.environ, "AIM_SORRY_OUT": str(out)},
                                capture_output=True, text=True, encoding="utf-8")
        if result.returncode or not out.exists():
            sys.stderr.write(result.stdout + result.stderr)
            raise SystemExit("Lean could not report the open proofs. Is the build up to date?")
        return [json.loads(line) for line in out.read_text(encoding="utf-8").splitlines() if line]


def source_path(row):
    return row["module"].replace(".", "/") + ".lean"


def mark_derived(rows):
    """Set the kind of an instance made by `deriving` to `derived instance`."""
    lines = {}
    for row in rows:
        if row["kind"] != "instance":
            continue
        path = source_path(row)
        if path not in lines:
            file = REPO / path
            lines[path] = file.read_text(encoding="utf-8-sig").split("\n") if file.exists() else []
        text = lines[path][row["line"] - 1] if row["line"] <= len(lines[path]) else ""
        if re.match(r"\s*deriving\b", text):
            row["kind"] = "derived instance"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--no-build", action="store_true", help="Do not run lake build first")
    parser.add_argument("--module", action="append", default=[], metavar="MODULE",
                        help="Read this module and what it imports, in place of the whole project "
                             "(for example Aim.Relations.RelationsAggregator); may be repeated")
    parser.add_argument("--folder", help="List only declarations in a top-level Aim folder, e.g. Algebra")
    parser.add_argument("--full", action="store_true",
                        help="Name every open proof a declaration rests on, and list every open proof")
    parser.add_argument("--json", action="store_true", help="Print the rows Lean reports, one JSON object per line")
    parser.add_argument("--strict", action="store_true",
                        help="Exit with status 1 when a sorry stands for a value or is part of a statement")
    args = parser.parse_args()
    if args.folder and ("/" in args.folder or "\\" in args.folder or
                        not (REPO / "Aim" / args.folder).is_dir()):
        parser.error("--folder must name an existing top-level Aim folder")

    if not args.no_build:
        result = subprocess.run(["lake", "build", *args.module], cwd=REPO,
                                stdout=subprocess.DEVNULL if args.json else None)
        if result.returncode:
            raise SystemExit("The build failed. The open proofs are reported after a successful build."
                             + ("" if args.module else " Use --module to read a part that compiles."))

    rows = sorted(ask_lean(args.module), key=lambda r: (r["module"], r["line"], r["decl"]))
    mark_derived(rows)
    if args.json:
        for row in rows:
            print(json.dumps(row, ensure_ascii=False))
        return

    def listed(row):
        return not args.folder or row["module"].split(".")[1:2] == [args.folder]

    def place(row):
        return f"{source_path(row)}:{row['line']}"

    def short(name):
        return name.removeprefix("Aim.")

    provable = [row for row in rows if row["kind"] in PROVABLE and listed(row)]
    own = [row for row in provable if row["proof"] or row["data"]]
    resting = [row for row in provable if not (row["proof"] or row["data"]) and row["holes"]]
    clear = len(provable) - len(own) - len(resting)
    scope = ", ".join(args.module) if args.module else "the whole project"
    print(f"Read from the compiled project ({scope}): {len(rows)} declarations"
          + (f"; listing Aim/{args.folder} only." if args.folder else "."))
    print(f"\nTheorems and instances: {len(provable)}")
    print(f"  with a sorry of their own:                  {len(own):5}")
    print(f"  no sorry of their own, resting on one:      {len(resting):5}")
    print(f"  resting on no sorry:                        {clear:5}")

    mistakes = [row for row in rows if listed(row) and (row["data"] or row["statement"])]
    print(f"\nA sorry that stands for a value or is part of a statement: {len(mistakes)}")
    for row in mistakes:
        what = " and ".join(word for word, flag in (("a value", row["data"]), ("the statement", row["statement"])) if flag)
        print(f"  {short(row['decl'])}  ({row['kind']}, {place(row)}): in {what}")

    print(f"\nNo sorry of their own, resting on an open proof: {len(resting)}")
    by_file = defaultdict(list)
    for row in resting:
        by_file[source_path(row)].append(row)
    for path, group in by_file.items():
        print(f"  {path}")
        for row in group:
            holes = sorted(short(hole) for hole in row["holes"])
            shown = holes if args.full else holes[:4]
            more = f" (+{len(holes) - len(shown)} more)" if len(holes) > len(shown) else ""
            print(f"    {row['line']:>5}  {short(row['decl'])}  <-  {', '.join(shown)}{more}")

    others = [row for row in rows if listed(row) and row["kind"] not in PROVABLE
              and not (row["proof"] or row["data"]) and row["holes"]]
    if others:
        print(f"\nDefinitions that use a declaration with a sorry: {len(others)}")
        for row in others:
            holes = sorted(short(hole) for hole in row["holes"])
            shown = holes if args.full else holes[:4]
            more = f" (+{len(holes) - len(shown)} more)" if len(holes) > len(shown) else ""
            print(f"  {short(row['decl'])}  ({row['kind']}, {place(row)})  <-  {', '.join(shown)}{more}")

    # Every open proof, by the theorems and instances that rest on it. The
    # dependents are counted over the whole project, not only the folder.
    holes = {row["decl"]: row for row in rows if row["proof"] or row["data"]}
    dependents = defaultdict(int)
    for row in rows:
        if row["kind"] in PROVABLE:
            for hole in row["holes"]:
                dependents[hole] += 1
    ranked = sorted((row for row in holes.values() if listed(row) and dependents[row["decl"]]),
                    key=lambda row: (-dependents[row["decl"]], row["decl"]))
    print(f"\nOpen proofs that a theorem or instance rests on: {len(ranked)} of "
          f"{sum(1 for row in holes.values() if listed(row))}")
    for row in ranked if args.full else ranked[:20]:
        print(f"  {dependents[row['decl']]:>4}  {short(row['decl'])}  ({place(row)})")
    if not args.full and len(ranked) > 20:
        print(f"  ... and {len(ranked) - 20} more; run with --full to list them.")
    raise SystemExit(1 if args.strict and mistakes else 0)


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
