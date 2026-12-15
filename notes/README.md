# Adventures in Mathematics: the series

The series is organized as **volumes > books > chapters**. Volume I begins with **Book I: The Natural Numbers**, reserved for William's
constructions of the natural numbers. Its body is empty. A second book and a
second volume with two books remain neutral placeholders for the series layout.

```text
notes/
  common/                     shared TeX framework and series setup
  images/                     shared mathematician portraits
  volume-i.tex                complete Volume I
  volume-i-the-natural-numbers.tex          The Natural Numbers, standalone
  volume-i-book-ii.tex         standalone Volume I, Book II
  volume-i/
    index.tex                 assembles the books
    the-natural-numbers/index.tex  construction chapter inputs (empty)
    book-ii/index.tex
  volume-ii.tex               complete Volume II
  volume-ii-book-i.tex
  volume-ii-book-ii.tex
  volume-ii/                  same layout as Volume I
  references/                independent reference sheets, retained
```

Volume roots and standalone book roots consume the same content files.
Books have separate divider pages in a volume; chapter numbering restarts
within each book. Use unique labels across the series (for example,
`vol-i:book-i:definition-name`). Cross-volume references can be wired when
there is content to reference; no external LRA auxiliary files are loaded.
The Lean operator-precedence reference note is also retained separately.
[`librarian.md`](librarian.md) explains how to search the book library.

## Build

From the repository root, with LuaLaTeX and latexmk installed:

```powershell
latexmk -cd -lualatex -interaction=nonstopmode -halt-on-error -outdir=build notes/volume-i.tex
latexmk -cd -lualatex -interaction=nonstopmode -halt-on-error -outdir=build notes/volume-i-the-natural-numbers.tex
```

To build every volume and standalone book:

```powershell
Get-ChildItem notes/volume-*.tex | ForEach-Object {
  latexmk -cd -lualatex -interaction=nonstopmode -halt-on-error -outdir=build $_.FullName
  if ($LASTEXITCODE -ne 0) { throw "TeX build failed: $_" }
}
```

PDFs go to `notes/build/`, which is ignored by Git. A full TeX Live or MiKTeX
installation supplies the framework packages. No sibling LRA checkout,
Docker image, or Lean build is needed. For Overleaf, upload `notes/`, choose
a volume or book root, and select LuaLaTeX.

To add a volume or book, copy a root and its content folder, update its title
and input paths, and add the book to the owning volume's `index.tex`.
Keep package configuration in `common/`; write chapters in the book folders.

## Provenance

The framework was copied on 7 December 2026 from the local `lra-common`
checkout, whose HEAD was `0c10ca40fa0aee605ba503d344f82cc7b337c0b0`.
The BSD licence is retained at `common/LICENSE.md`.
`volume-preamble.tex` is adapted to remove LRA's external-volume reference
discovery, so the book cannot pick up references from other checkouts.
The remaining framework files retain their upstream names and macros.
Optional upstream dedication, proof-template, and notation documents are not
included in the book. AIM notation remains governed by
[`conventions.json`](../Aim/Common/conventions.json).

Portraits were copied from `lra-governance/mathemeticians/` and its
`lra-primary-series/` folder. The primary-series Euclid portrait takes precedence
over the alternate portrait. The source licence is at `images/LICENSE.md`.

The former Enderton note, Pinter bibliography, source-note style, conventions,
and conversation handoffs have been removed. Their committed versions remain
in Git history. This series replaces that source-by-source notes setup.

## Writing

Use the shared theorem environments and semantic boxes as material is added.
Keep mathematical statements, source citations, and Lean verification status
distinct. Preserve learner proofs unless explicitly asked to write one.
Repository instructions in `AGENTS.md` and the project notation conventions
apply to new chapters.
