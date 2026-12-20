# Generators for the Google Docs notes

The study notes kept as Google Docs are written through the Docs API: a
script builds the requests, and a session sends them. This folder holds
the scripts. It was moved here from the ignored folder `output/docs/` on
19 December 2026 so that the work can be taken up on any machine.

What the scripts write (request batches, copies of a document as read)
is not tracked. It goes to `output/docs/<document>/`.

## Files

| File | What it is |
|---|---|
| `docgen.py` | `Builder(pos)`: headings, paragraphs, code blocks, tables, Lean notes, and the Axiom and Definition boxes. `requests()` returns the insert requests and the style requests as two lists. |
| `check_doc.py` | `check_doc.py <read result> [style batch]`: prints the outline of a document as read; with a style batch, checks every range in it against the document. It must end `bad: 0` before the batch is sent. |
| `verify_text.py` | The comparison behind each folder's `verify.py`: the text the generators produce against the text of the document as read. |
| `category-theory-notes/` | The generators for "Category Theory Notes", id `11HCdOpqa_L1FYRJI96hRhptu0r_lHIobgsjLYXJZCUo`. |
| `set-theory-notes/` | The generators for "Set Theory Notes", id `1dzv9gnV3_iMEgSnSw4dv1c7qMn7Vrh8CkOYj4eWR1bk`. |

In `category-theory-notes/`:

| File | What it is |
|---|---|
| `add_parts_1_2.py` | Parts one and two: the metagraph; the metacategory. |
| `add_part_3.py` | Part three: the axioms, commutative diagrams, the axioms that the book does not label, the file and its namespace, "The file so far". With the fourth argument `diagram-notes` it rebuilds only the paragraphs under Definition 3.3; with `tail` it rebuilds the part from "The axioms that are not labelled" on; with `tail+4` it writes part four after that as well. |
| `add_part_4.py` | Part four: the axioms of a category in set theory. |
| `verify.py` | `verify.py <read result>`: checks that the three generators say what the document says, paragraph by paragraph. |
| `build.py` | Builds the Word file that the document was first made from. It carries the named styles of the style guide. |
| `paths.py` | Where the generators read and write. The Lean shown in the document is read from `Aim/CategoryTheory/MetaCategory.lean`, so there is no second copy to keep. |

In `set-theory-notes/`:

| File | What it is |
|---|---|
| `add_lean_format.py`, `add_starting_out.py`, `add_first_axioms.py`, `add_pairing.py`, `add_union.py`, `add_power.py`, `add_separation.py` | One generator for each part of the document, in the order of the parts. Each takes the index of the document's final newline. |
| `LeanFormat.lean`, `StartingOut.lean`, `FirstAxioms.lean`, `Pairing.lean`, `Union.lean`, `Power.lean`, `Separation.lean` | The Lean shown in each part. Each compiles on its own with `lake env lean <file>`; a generator reports any code line of its part that is not in its file. They are outside `Aim/` and are not part of the library. |
| `verify.py` | `verify.py <read result>`: checks the seven generators against the document. |
| `fix_font.py` | Gives chosen signs the font Noto Sans Math, so that Docs does not draw them with a small fallback font. |
| `retype.py`, `fix_union.py` | Two repairs that were made once (the move from `Type u` to `Type`; the diagram of the union part). Kept as a record of how such a repair is written. |
| `build.py` | Builds the Word file that the document was first made from. |
| `paths.py` | Where the generators write. |

"Set Theory Notes" is shared working notes: the user types in it. Never
generate a part again over the page without reading the document and
running `verify.py` first.

## The routine for an edit

1. Read the document (`read_doc`). The result is too large for a reply
   and is saved to a file; copy it to `output/docs/<document>/`.
2. Run `verify.py` on it. If the texts differ, someone typed in the
   document or the Lean file changed: settle that first.
3. Change the generator, then run it with the indices it asks for. Each
   script says in its first lines which indices those are.
4. Send the insert batch with `update_doc`, guarded by
   `writeControl.requiredRevisionId`.
5. Read the document again and run `check_doc.py` on the style batch.
6. Send the style batches, each guarded by the revision the last one
   returned.
7. Read the document once more and run `verify.py`.

Three things that went wrong and are worth knowing:

- A code line over 74 characters wraps in a code block.
- The check of code lines against the Lean file ignores indentation.
  After moving a `b.code` block in a generator, compare its lines with
  the Lean file, indentation included.
- Text inserted where a bold run stood comes out bold. Clear `bold` on
  the new range before the style batch.
- Print with `PYTHONIOENCODING=utf-8`; the Windows console cannot show
  the mathematical signs.

## Not here

The builders of the HTML guides (`bounds-and-extrema`,
`intervals-and-betweenness`, `proof-session-refresher`) are still in
`output/docs/` and are not tracked. They make a document once from
HTML; they do not edit a document in place.
