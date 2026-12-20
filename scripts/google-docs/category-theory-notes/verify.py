# -*- coding: utf-8 -*-
"""verify.py <read_doc result>

Checks that the three generators in this folder still say what the Google
Doc "Category Theory Notes" says. See ../verify_text.py for what is
compared. Exit code 0 when the texts agree, 1 when they do not.
"""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))
from verify_text import run

if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    run(HERE, [("add_parts_1_2.py", ["1", "2"], "batch-insert.json"),
               ("add_part_3.py", ["1", "2"], "p3-insert.json"),
               ("add_part_4.py", ["1", "2"], "p4-insert.json")], sys.argv[1])
