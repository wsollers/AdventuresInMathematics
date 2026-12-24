# Adventures in Mathematics

A volume groups books in reading order. Each book and its *Associated Theorems*
companion builds independently. There is no volume PDF.

## Volume 1 — Foundations

| Book | Main TeX root | Companion TeX root | Bibliography |
| --- | --- | --- | --- |
| 1 | [Logic](volume-i/logic/index.tex) | [Book 1 — Associated Theorems](volume-i/logic/associated-theorems/index.tex) | [BibTeX](volume-i/logic/references.bib) |
| 2 | [Set Theory](volume-i/set-theory/index.tex) | [Book 2 — Associated Theorems](volume-i/set-theory/associated-theorems/index.tex) | [BibTeX](volume-i/set-theory/references.bib) |
| 3 | [Relations, Order and Functions](volume-i/relations-order-and-functions/index.tex) | [Book 3 — Associated Theorems](volume-i/relations-order-and-functions/associated-theorems/index.tex) | [BibTeX](volume-i/relations-order-and-functions/references.bib) |
| 4 | [Construction of the Number Systems](volume-i/construction-of-the-number-systems/index.tex) | [Book 4 — Associated Theorems](volume-i/construction-of-the-number-systems/associated-theorems/index.tex) | [BibTeX](volume-i/construction-of-the-number-systems/references.bib) |

[Foundations](volume-i/foundations.tex) supplies the reading order, cover portraits
and shared Cantor page. Each pair uses the same portrait. Book 2 opens with
[Preliminaries](volume-i/set-theory/chapter-01/index.tex) and
[Axiom of Extensionality](volume-i/set-theory/chapter-02/index.tex).
Its [reading notes and chapter plan](volume-i/set-theory/NOTES.md) describe
the chapters by axiom. William’s constructions of the natural numbers belong
in Book 4.

## Which results belong in the main book?

**Formalize the mathematics in Lean first.** Keep the main books readable in
sequence without opening a companion. A companion may rely on the main text.
A reader should never have to go the other way.

1. Record the fully qualified Lean name beside each result in its TeX source.
   A comment such as `% Lean: Aim.Set.mem_univ` is enough to find it again.
2. Start with the results the book sets out to teach. Follow their statement
   and proof dependencies back through earlier chapters and books. Keep every
   mathematical prerequisite in the main sequence, even a lemma used just once.
3. Put optional variants, special cases and side results in the companion,
   grouped by the main chapter they extend. If a later main proof needs one,
   move it to the main text before its first use and update the references.

The [proof atlas](../README.md#proof-atlas) shows direct uses under **Cited by**.
Its [data generator](../scripts/proof_map.py) records dependencies of statements
and proofs separately. Follow the chain through intermediate lemmas. A single
use can support a whole chapter, and a chapter’s main theorem may have no
callers at all. Recheck placement as new proofs replace `sorry`. The atlas omits
anonymous examples and exercises. Use the [dependency audit](../scripts/sorry_audit.py)
to check for proof holes in prerequisites.

## Writing and building

Each book directory has two document roots. Build the book from `index.tex`
or its companion from `associated-theorems/index.tex`. Both use paths relative
to `notes/`. The book index lists chapter indexes in reading order. Each
chapter index supplies the chapter title and label, then inputs its files in
order. Use the same pattern inside the companion as chapters are added.

```text
volume-i/set-theory/
  index.tex
  references.bib
  NOTES.md
  associated-theorems/
    index.tex
    chapter-02/
      index.tex
      counterexamples.tex
  chapter-01/
    index.tex
    introduction-to-sets.tex
    sets.tex
  chapter-02/
    index.tex
    axiom.tex
    figure-extensionality.tex
    equality.tex
    consequences.tex
    uniqueness.tex
```

To add Chapter 3, create `chapter-03/index.tex` and add
`\input{volume-i/set-theory/chapter-03/index}` after Chapter 2 in the book
index. The contents page follows that order.

### Notation and glossary

[Book 2](volume-i/set-theory/index.tex) loads
[`common/book-references.tex`](common/book-references.tex) after the book
preamble. At the first use of a symbol, record its key, mathematical form
and reading. Record a term with its plain-text heading and definition.

```tex
\RecordSymbol{member}{x\in A}{\(x\) is an element of \(A\).}
\RecordTerm{Membership}{The primitive relation between an element and a set to which it belongs.}
```

Place the commands in the surrounding prose, outside formulas and headings.
Keep each marker on the page where the symbol or term appears. The first
entry for each key or heading wins. After the last chapter, use
`\backmatter`, `\PrintBookNotation` and `\PrintBookGlossary`. The notation
list follows the order of introduction. The glossary sorts alphabetically.
Both lists link back to the first recorded page. The normal book build
resolves the links. These entries explain the notation used in the book.
Project-wide conventions remain in [conventions.json](../Aim/Common/conventions.json).

Each book shares a `references.bib` with its companion. The four files start
empty. When adding the first citation to a document, add the entry to the
book’s file and uncomment `\bibliographystyle` and `\bibliography` at the
end of that document’s root. Each PDF lists only the works it cites.

Each document starts at Chapter 1. Companion theorem numbers have an `A.`
prefix. Use distinct labels such as `v1:b1:main:topic` and `v1:b1:at:topic`.
Use the shared environments and [project conventions](../Aim/Common/conventions.json).
Keep source citations and Lean proof status distinct. Leave learner proofs open
unless explicitly asked to write them.

### Docker build

From the repository root, with Docker Compose and Linux containers enabled,
build all four books and their companions.

```sh
docker compose -f notes/compose.yaml run --rm books
```

The first run downloads TeX Live. Subsequent runs reuse the local image.
The [Compose service](compose.yaml) mounts the notes read-only and writes the
PDFs to `notes/build/foundations/`, ignored by Git. The [build script](docker/build.sh)
checks for missing roots and compiles each document with its own temporary
indexes. It checks the logs and PDF files before copying any finished books.

The [GitHub Actions workflow](../.github/workflows/build-notes.yml) runs this
command for relevant pull requests and pushes to `main`. You can also run it
manually. Download the **foundations** artifact from a successful run.

The build uses an updated snapshot of the [TeX Live image](https://hub.docker.com/r/texlive/texlive)
from the former `lra-governance/docker/lra-tex-dev` setup. Compose pins it by
digest and uses its bundled LuaLaTeX, latexmk, BibTeX and MakeIndex directly.
To refresh the toolchain, run `docker buildx imagetools inspect texlive/texlive:latest`,
replace the digest in `compose.yaml` with the top-level digest and rerun the build.

### Native build

With Bash, LuaLaTeX and latexmk installed, run the same script from
`notes/` and pass the output directory.

```sh
cd notes
bash docker/build.sh build/foundations
```

For a single book, run latexmk **from `notes/`** so it can find the shared
files. Set a distinct job name for each root. From the repository root in PowerShell:

```powershell
Push-Location notes
latexmk -lualatex -interaction=nonstopmode -halt-on-error -jobname=volume-i-set-theory -outdir=build/foundations volume-i/set-theory/index.tex
Pop-Location
```

PDFs go to `notes/build/foundations/`, ignored by Git. For Overleaf, upload
`notes/`, select a root from the table and choose LuaLaTeX. The TeX build
needs neither a sibling checkout nor a Lean build.

## Series history and sources

The previous series grouped books into Logic, Sets, and Proof (I), Origins
of Numbers (II), Classical Analysis (III), Mathematical Spaces (IV), Modern
Analysis (V), Algebra (VI), Advanced Logic (VII), and Applied and Computational
Mathematics (VIII). This is a historical outline. Foundations brings the
number-system constructions into the first volume. Later volumes remain open.

- The [shared framework](common/volume-preamble.tex) came from `lra-common`
  at `0c10ca40fa0aee605ba503d344f82cc7b337c0b0` on 7 December 2026.
  External volume reference discovery is disabled.
- The [cover](common/book-preamble.tex) and volume page adapt
  `lra-volume-i/volume-i/frontmatter.tex` and `cantor-quote.tex`
  under the [BSD licence](common/LICENSE.md). The “probably” attribution
  preserves the original joke. It is not a historical quotation.
- [Portraits](images/) came from `lra-governance/mathemeticians/` and its
  `lra-primary-series/` folder under the [image licence](images/LICENSE.md).
  Frege and Zermelo retain their earlier subjects. Birkhoff comes from
  *Lattice and Order Theory* and Dedekind from *Origins of Numbers*.

[Reference sheets](references/README.md), the [proof log](proof-log/README.md),
[operator precedence](lean-operator-precedence.md) and the
[library search guide](librarian.md) remain separate.
