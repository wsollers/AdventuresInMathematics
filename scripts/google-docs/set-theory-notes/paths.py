# -*- coding: utf-8 -*-
"""Where the generators of "Set Theory Notes" read and write.

The generators and the Lean snippets beside them are tracked in git.
What the generators write (request batches) is not: it goes to
output/docs/set-theory-notes/, which git ignores. Set the environment
variable DOCGEN_OUT to write somewhere else."""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, os.path.join(HERE, ".."))          # docgen.py
OUT = os.environ.get("DOCGEN_OUT") or os.path.join(REPO, "output", "docs", "set-theory-notes")
os.makedirs(OUT, exist_ok=True)
