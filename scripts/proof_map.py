#!/usr/bin/env python3
"""Write the data of the proof atlas page, `site/proof-map/data.json`.

The page `site/proof-map/index.html` draws every declaration of the project
on a wheel: one sector for each top-level folder of `Aim/`, divided by module,
with one mark for each declaration. This script asks Lean, from the compiled
project (`scripts/ProofMap.lean`), for the declarations and for what each one
cites, and writes them as the one file the page reads.

It builds first (`lake build` does nothing when the build is up to date) and
stops if the build fails.

    python scripts/proof_map.py              # build, then write the data
    python scripts/proof_map.py --no-build   # read the project as compiled
    python scripts/proof_map.py --check      # exit 1 if the data is out of date

To look at the page, serve the `site/` folder and open `proof-map/`:

    python -m http.server 8137 --directory site

What the data holds, for each declaration: its name, module, source line and
kind; whether it has a `sorry` of its own; its documentation comment and its
statement as Lean prints it, both shortened; and the declarations its
statement and its proof refer to. `scripts/ProofMap.lean` says which
declarations are listed and how a reference to a helper is followed.

Not seen: an `example`, and so an `exercise` or a `counterexample`, because it
leaves no declaration behind; the files under `tests/`; and `validation/`.
"""
import argparse
from collections import Counter
import json
import os
import pathlib
import subprocess
import sys
import tempfile

from check_conventions import REPO

SCRIPT = "scripts/ProofMap.lean"
DATA = REPO / "site" / "proof-map" / "data.json"
KINDS = {"theorem", "definition", "instance", "class", "structure", "inductive",
         "field", "axiom", "opaque"}


def ask_lean():
    """The lines `scripts/ProofMap.lean` writes, as objects."""
    with tempfile.TemporaryDirectory() as folder:
        out = pathlib.Path(folder) / "proof-map.jsonl"
        result = subprocess.run(["lake", "env", "lean", SCRIPT], cwd=REPO,
                                env={**os.environ, "AIM_PROOF_MAP_OUT": str(out)},
                                capture_output=True, text=True, encoding="utf-8")
        if result.returncode or not out.exists():
            sys.stderr.write(result.stdout + result.stderr)
            raise SystemExit("Lean could not list the declarations. Is the build up to date?")
        return [json.loads(line) for line in out.read_text(encoding="utf-8").splitlines() if line]


def build_document(rows):
    """The document the page reads, in a fixed order so that it can be compared."""
    rows = sorted(rows, key=lambda row: (row["module"], row["line"], row["key"]))
    # The page names a declaration as the source writes it. Two private
    # declarations of different modules may share that name, so the second
    # one met is told apart by its module.
    taken = Counter()
    identifier = {}
    for row in rows:
        name = row["name"]
        identifier[row["key"]] = name if not taken[name] else f"{name} ({row['module']})"
        taken[name] += 1
    if len(set(identifier.values())) != len(rows):
        raise SystemExit("Two declarations were given the same identifier.")

    nodes = []
    for row in rows:
        if row["kind"] not in KINDS:
            raise SystemExit(f"{row['name']} has the unknown kind {row['kind']!r}.")
        unknown = [key for key in row["statementUses"] + row["proofUses"] if key not in identifier]
        if unknown:
            raise SystemExit(f"{row['name']} cites declarations that are not listed: {unknown[:5]}")
        nodes.append({
            "id": identifier[row["key"]],
            "name": row["name"],
            "module": row["module"],
            "source": row["module"].replace(".", "/") + ".lean",
            "line": row["line"],
            "kind": row["kind"],
            "status": "pending" if row["open"] else "checked",
            "doc": row["doc"],
            "statement": row["statement"],
            "statementDependencies": sorted(identifier[key] for key in row["statementUses"]),
            "proofDependencies": sorted(identifier[key] for key in row["proofUses"]),
        })
    pending = sum(node["status"] == "pending" for node in nodes)
    return {
        "schemaVersion": 1,
        "generator": "scripts/proof_map.py",
        "summary": {
            "declarations": len(nodes),
            "dependencies": sum(len(set(node["statementDependencies"]) | set(node["proofDependencies"]))
                                for node in nodes),
            "checked": len(nodes) - pending,
            "pending": pending,
        },
        "nodes": nodes,
    }


def render(document):
    return json.dumps(document, ensure_ascii=False, separators=(",", ":")) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--no-build", action="store_true", help="Do not run lake build first")
    parser.add_argument("--check", action="store_true",
                        help="Write nothing; exit with status 1 if site/proof-map/data.json is out of date")
    args = parser.parse_args()

    if not args.no_build:
        if subprocess.run(["lake", "build"], cwd=REPO).returncode:
            raise SystemExit("The build failed. The proof atlas is written after a successful build.")

    document = build_document(ask_lean())
    text = render(document)
    summary = document["summary"]
    counts = (f"{summary['declarations']} declarations, {summary['dependencies']} dependencies, "
              f"{summary['pending']} with an open proof")
    if args.check:
        current = DATA.read_text(encoding="utf-8") if DATA.exists() else ""
        if current != text:
            print(f"{DATA.relative_to(REPO).as_posix()} is out of date. Run python scripts/proof_map.py.")
            raise SystemExit(1)
        print(f"{DATA.relative_to(REPO).as_posix()} is up to date: {counts}.")
        return
    DATA.parent.mkdir(parents=True, exist_ok=True)
    DATA.write_text(text, encoding="utf-8", newline="\n")
    print(f"Wrote {DATA.relative_to(REPO).as_posix()}: {counts}.")


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
