# -*- coding: utf-8 -*-
"""Where the generators of "Category Theory Notes" read and write.

The generators are tracked in git. What they write (request batches) is
not: it goes to output/docs/category-theory-notes/, which git ignores.
Set the environment variable DOCGEN_OUT to write somewhere else."""
import io, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, os.path.join(HERE, ".."))          # docgen.py
OUT = os.environ.get("DOCGEN_OUT") or os.path.join(REPO, "output", "docs", "category-theory-notes")
os.makedirs(OUT, exist_ok=True)
LEAN_FILE = os.path.join(REPO, "Aim", "CategoryTheory", "MetaCategory.lean")


def lean_block():
    """The text of MetaCategory.lean from its `namespace` line to its `end` line."""
    lines = io.open(LEAN_FILE, encoding="utf-8").read().split("\n")
    a = next(i for i, l in enumerate(lines) if l.startswith("namespace Aim.MetaCategory"))
    b = next(i for i, l in enumerate(lines) if l.startswith("end Aim.MetaCategory"))
    return "\n".join(lines[a:b + 1])
