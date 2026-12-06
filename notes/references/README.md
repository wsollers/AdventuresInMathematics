# Mathematical reference sheets

Three independent references, modeled on the compact tables in
`../../ordered_field_reference.pdf`. These are standalone reference sheets,
not source-book notes or chapters of the assembled book. No learner proofs
are supplied. The set and order sheets use the project-owned interfaces;
the integral table is classical calculus, not a report of Lean coverage.

| Reference | Retained source | Compiled artifact |
| --- | --- | --- |
| Set theory | [LaTeX](set_theory_reference.tex) | [PDF](set_theory_reference.pdf) |
| Order theory | [LaTeX](order_theory_reference.tex) | [PDF](order_theory_reference.pdf) |
| Table of integrals | [LaTeX](table_of_integrals.tex) | [PDF](table_of_integrals.pdf) |

The shared presentation is in [aim-reference.sty](aim-reference.sty).
From this directory, build each separately:

```powershell
pdflatex -interaction=nonstopmode -halt-on-error set_theory_reference.tex
pdflatex -interaction=nonstopmode -halt-on-error order_theory_reference.tex
pdflatex -interaction=nonstopmode -halt-on-error table_of_integrals.tex
```

Set-theory provenance: `Aim/SetTheory/Interface/` and
`Aim/SetTheory/Theorems/`. Order-theory provenance: `Aim/OrderTheory/`.
The references describe mathematical statements and distinguish their
hypotheses; they do not certify that existing learner proofs are complete.
Integral formulas are independently written standard identities, with
real domains and parameter restrictions stated explicitly.
