# -*- coding: utf-8 -*-
"""verify.py <read_doc result>

Compares the seven generators in this folder, in the order of the parts,
with the Google Doc "Set Theory Notes". See ../verify_text.py for what is
compared. Exit code 0 when the texts agree, 1 when they do not.

The document is shared working notes: the user types in it, and it was
revised in place after the parts were entered (retype.py, fix_union.py).
So a difference is not by itself a fault. It says where a generator no
longer matches the page, which matters before a part is generated again.
"""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))
from verify_text import run

PARTS = ["lean_format", "starting_out", "first_axioms", "pairing", "union", "power", "separation"]

if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    run(HERE, [("add_%s.py" % p, ["100"], "batch-insert.json") for p in PARTS], sys.argv[1])
