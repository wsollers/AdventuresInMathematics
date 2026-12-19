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
| `category-theory-notes/` | The generators for "Category Theory Notes", id `11HCdOpqa_L1FYRJI96hRhptu0r_lHIobgsjLYXJZCUo`. |

In `category-theory-notes/`:

| File | What it is |
|---|---|
| `add_parts_1_2.py` | Parts one and two: the metagraph; the metacategory. |
| `add_part_3.py` | Part three: the axioms, commutative diagrams, the file and its namespace, "The file so far". With the fourth argument `diagram-notes` it rebuilds only the paragraphs under Definition 3.3. |
| `verify.py` | `verify.py <read result>`: checks that the two generators say what the document says, paragraph by paragraph. |
| `build.py` | Builds the Word file that the document was first made from. It carries the named styles of the style guide. |
| `paths.py` | Where the generators read and write. The Lean shown in the document is read from `Aim/CategoryTheory/MetaCategory.lean`, so there is no second copy to keep. |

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
- Text inserted where a bold run stood comes out bold. Clear `bold` on
  the new range before the style batch.
- Print with `PYTHONIOENCODING=utf-8`; the Windows console cannot show
  the mathematical signs.

## Not moved

The generators for "Set Theory Notes" are still in
`output/docs/set-theory-notes/` and are not tracked. Two small files
there, `docgen.py` and `check_doc.py`, forward to the ones in this
folder, so those generators run as before.
