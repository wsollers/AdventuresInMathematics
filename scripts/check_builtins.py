#!/usr/bin/env python3
"""List the Lean built-ins the project writes that no Formalization card shows.

Run it after a successful build. It builds first (`lake build` does nothing
when the build is up to date) and stops if the build fails. Then it reports

  1. declarations of Lean's core library (`Init`) that a project declaration
     depends on and writes by name, such as `Prod.mk.injEq` or `h.symm`, and
  2. tactics written in the project's proofs,

and of these lists the ones that no card of the Formalization deck shows.
These are the built-ins still to be learned from a card.

What is exact and what is a text match:

  * Which core declarations a project declaration depends on is asked of
    Lean, from the compiled project (`scripts/BuiltinsUsed.lean`).
  * "Writes by name" is a text match on the lines of that declaration. Most
    of what a compiled proof depends on was put there by a tactic or by
    notation (`Eq.mpr` by `rw`, `And` by `∧`); those are left out unless
    `--all` is given. A core declaration counts as written when its full
    name is written, when its last component is written after a dot on
    something that is not another declaration (`h.symm`, `.inl`), or when
    its last component is written alone in a file that opens its namespace.
  * Tactics are found by their first word at the start of a tactic, after
    the first `by` of a declaration. Lean supplies the list of first words;
    where they stand is read from text.
  * "A card shows it" means the name is written in the text of a card.

Names under `Lean.` are metaprogramming and are left out unless `--all`.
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

from check_conventions import REPO, strip_comments

DECK = "flashcards/content/formalization"
SCRIPT = "scripts/BuiltinsUsed.lean"
IDENT = r"[^\W\d][\w'!?]*"
DOTTED = re.compile(rf"(?<![\w'.]){IDENT}(?:\.{IDENT})*")
LEADING_DOT = re.compile(rf"(?<![\w'!?])\.({IDENT})")
OPEN = re.compile(rf"^\s*open\s+((?:{IDENT}(?:\.{IDENT})*\s*)+)", re.M)
BY = re.compile(r"(?<![\w'.])by(?![\w'])")
# What a tactic can follow: the start of a line, a bullet (U+00B7), `by`, a
# separator, or a tactic that takes another tactic.
BEFORE_TACTIC = (r"(?:^|\bby\b|[;·]|<;>|=>|\b(?:try|all_goals|any_goals|repeat|"
                 r"focus|iterate\s+\d+)\b)[ \t]*")
TACTIC = re.compile(BEFORE_TACTIC + rf"({IDENT})")


def ask_lean():
    """The lines `scripts/BuiltinsUsed.lean` writes, as objects."""
    with tempfile.TemporaryDirectory() as folder:
        out = pathlib.Path(folder) / "builtins.jsonl"
        result = subprocess.run(["lake", "env", "lean", SCRIPT], cwd=REPO,
                                env={**os.environ, "AIM_BUILTINS_OUT": str(out)},
                                capture_output=True, text=True, encoding="utf-8")
        if result.returncode or not out.exists():
            sys.stderr.write(result.stdout + result.stderr)
            raise SystemExit("Lean could not report the built-ins. Is the build up to date?")
        return [json.loads(line) for line in out.read_text(encoding="utf-8").splitlines() if line]


def deck_text(deck):
    """Every string a card shows, joined."""
    parts = []

    def walk(value):
        if isinstance(value, str):
            parts.append(value)
        elif isinstance(value, dict):
            for key, inner in value.items():
                if key not in ("id", "tags", "prerequisites", "source"):
                    walk(inner)
        elif isinstance(value, list):
            for inner in value:
                walk(inner)

    for path in sorted((REPO / deck).glob("*.json")):
        cards = json.loads(path.read_text(encoding="utf-8"))
        if isinstance(cards, list):
            walk(cards)
    return "\n".join(parts)


def names_in(text, known):
    """The dotted names written in `text`, and the words written after a dot
    as a field of something: `symm` in `h.symm` and in `(f x).symm`, `inl` in
    `.inl`. A word after a dot is not such a field when the name up to it is
    itself one of the `known` declarations: `intro` in `Iff.intro`."""
    tokens = set(DOTTED.findall(text))
    fields = set(LEADING_DOT.findall(text))
    for token in tokens:
        parts = token.split(".")
        for i in range(1, len(parts)):
            if ".".join(parts[:i + 1]) not in known:
                fields.add(parts[i])
    return tokens, fields


def names_it(name, tokens, fields, opened=()):
    """Whether a text with these names and fields writes the core declaration `name`."""
    if any(token == name or token.startswith(name + ".") for token in tokens):
        return True
    if "." not in name:
        return False
    namespace, last = name.rsplit(".", 1)
    if last in fields:
        return True
    return last in tokens and any(namespace == o or namespace.endswith("." + o) for o in opened)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--no-build", action="store_true", help="Do not run lake build first")
    parser.add_argument("--all", action="store_true",
                        help="Also list core declarations the proofs depend on without writing them, and Lean.* names")
    parser.add_argument("--known", action="store_true", help="Also list the built-ins a card already shows")
    parser.add_argument("--strict", action="store_true", help="Exit with status 1 when something is not shown by a card")
    parser.add_argument("--deck", default=DECK, help=f"Folder of the card files (default {DECK})")
    args = parser.parse_args()

    if not args.no_build:
        result = subprocess.run(["lake", "build"], cwd=REPO)
        if result.returncode:
            raise SystemExit("The build failed. The built-ins are reported after a successful build.")

    rows = ask_lean()
    declarations = sorted((row for row in rows if "decl" in row), key=lambda d: (d["module"], d["from"], d["decl"]))
    core = {row["core"]: row for row in rows if "core" in row}
    tactic_words = set(next(row["tactics"] for row in rows if "tactics" in row))

    cards = deck_text(args.deck)
    deck_tokens, deck_fields = names_in(cards, core)
    deck_words = set(re.findall(IDENT, cards))

    sources = {}

    def source(declaration):
        """The lines of the declaration's file without comments, and the namespaces the file opens."""
        path = declaration["module"].replace(".", "/") + ".lean"
        if path not in sources:
            file = REPO / path
            code = strip_comments(file.read_text(encoding="utf-8-sig")) if file.exists() else ""
            sources[path] = (code.split("\n"), [o for line in OPEN.findall(code) for o in line.split()])
        return (path, *sources[path])

    # Core declarations, by the project declarations that write them; and
    # tactics, by the lines that begin with them.
    users, tactics, seen = defaultdict(list), defaultdict(list), set()
    for declaration in declarations:
        path, lines, opened = source(declaration)
        own = lines[declaration["from"] - 1:declaration["to"]]
        tokens, fields = names_in("\n".join(own), set(declaration["uses"]))
        for name in declaration["uses"]:
            if not args.all and name.startswith("Lean."):
                continue
            if args.all or names_it(name, tokens, fields, opened):
                where = (path, declaration["from"])
                if where not in users[name]:
                    users[name].append(where)
        in_proof = False
        for number, line in enumerate(own, declaration["from"]):
            if not in_proof:
                found = BY.search(line)
                if not found:
                    continue
                in_proof, line = True, line[found.start():]
            for match in TACTIC.finditer(line):
                key = (path, number, match.group(1))
                if match.group(1) in tactic_words and key not in seen:
                    seen.add(key)
                    tactics[match.group(1)].append((path, number))

    def report(title, entries, describe):
        missing = [entry for entry in entries if not entry[2]]
        print(f"\n{title}: {len(entries)}, of which {len(missing)} not shown by a card")
        for name, places, known in entries:
            if known and not args.known:
                continue
            path, line = places[0]
            print(f"  {'shown    ' if known else 'NOT SHOWN'} {name}  ({len(places)} use{'' if len(places) == 1 else 's'}, "
                  f"first {path}:{line})")
            if not known:
                for text in describe(name).split("\n"):
                    if text:
                        print(f"              {text}")
        return len(missing)

    print(f"{len(declarations)} project declarations read from the compiled project; "
          f"cards read from {args.deck}.")
    by_use = lambda item: (-len(item[1]), item[0])
    missing = report("Core declarations" + (" the proofs depend on" if args.all else " written by name"),
                     [(name, places, names_it(name, deck_tokens, deck_fields)) for name, places in sorted(users.items(), key=by_use)],
                     lambda name: f"{core[name]['kind']}: {core[name]['sig']}" if name in core else "")
    missing += report("Tactics",
                      [(name, places, name in deck_words) for name, places in sorted(tactics.items(), key=by_use)],
                      lambda name: "")
    if not args.known:
        print("\nRun with --known to list the built-ins a card already shows.")
    raise SystemExit(1 if args.strict and missing else 0)


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
