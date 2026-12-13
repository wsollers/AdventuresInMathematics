# Formalization progress

**Lean was not run and the proofs remain unverified.** `implemented` means
a proof script was written, `referenced` a definition reused, and `open`
an identified item without a full solution. Unprocessed pages are not
counted as completed items or as zero gaps.

| Chapter | Reviewed scope | Implemented | Referenced | Open |
|---|---|---:|---:|---:|
| 1 | §§1.1–1.11, PDF 23–50, including the challenging problems and Notes 1–8 | 238 | 16 | 0 |
| 2 | §§2.1–2.14, PDF 51–124, including the challenging problems and Notes 9–35 | 465 | 22 | 9 |
| 3 | §§3.1–3.12, PDF 125–238, including the challenging problems and Notes 36–72 | 549 | 25 | 27 |
| 4 | §§4.1–4.7, PDF 239–284, including the challenging problems and Notes 73–88 | 378 | 24 | 4 |
| 5 | §§5.1–5.10, PDF 285–372, including the challenging problems and Notes 89–146 | 581 | 16 | 19 |
| 6 | §§6.1–6.9, PDF 373–417, including the challenging problems and Notes 147–160 | 374 | 21 | 7 |
| 7 | §§7.1–7.3, PDF 418–443:18, including Notes 161–180 | 186 | 6 | 5 |
| A | §§A.1–A.9, PDF 965–991, including Notes 387–393 | 177 | 7 | 1 |

Next: §7.4, PDF 443:19 (printed 421).
The rest of Chapter 7 and Chapters 8–13 are not counted.
The transcendence proofs for π and e are outstanding. The other Chapter 2
issues concern six terms versus six updates, the ratio of an exponential
graph, the Newton error identity, a binomial numerator, an attained tail
bound, zero factors in geometric means and a wrong denominator in Note 26.
Chapter 3 records indexing, sign, endpoint and domain obstructions. Among
them are the zero weight in 3.5.14, the one-sided range in Note 56, the
complex boundary in 3.6.25 and the missing reciprocal in 3.8.2. The
literal reading of the product claim on PDF 209 is distinguished from
the contextual claim about convergence of the formal product. The final
sections record the missing sine factor, the missing prefix-ratio limit,
the starting points for iterated logarithms, the subdivision sum (1/3,
not 3) and the free exponent index in Exercise 3.12.12.
Chapter 4 distinguishes the unique family of components from its many
enumerations. The other three issues concern empty sets or families:
real extremal bounds in 4.3.15, a sequence of covering intervals in
4.5.18 and compactness of an intersection in Note 79.
Chapter 5 records domain and endpoint issues for square roots, the
Dirichlet function, distance, reciprocals and extrema. The decimal
digit averages reach nine, not ten. Compactness is not necessary for
all continuous functions on a domain to be uniformly continuous.
Notes 121 and 137 need disjointness and surjectivity respectively;
the corresponding exercises do not. A monotonic function may have a
removable endpoint, and finite lists of geometric jump weights do not
sum to one. The inverse series may need an extension below the range;
uniform extension from an arbitrary subset to the whole line can fail.
Chapter 6 records two empty-set exceptions (6.5.2 and 6.5.4), a
finite index instead of a countable union (Note 148), the missing
strict margin in Note 158, and the distinction between relative and
ambient openness in Theorem 6.27. The two distances in 6.7.7 can be
one quarter and one sixth. In 6.9.1 it is the discontinuity set that
must be meagre, as a constant function demonstrates.
In Chapter 7 the Dirichlet function is continuous at zero but still
has no finite right derivative there (7.2.23). Equation (4) on PDF 431
uses mismatched evaluation points; the corrected identity gives the
quotient rule. Differentiability at one point neither preserves intervals
nearby nor ensures a nonzero image diameter. The inverse of the cube
function has no finite slope at zero.
The unrestricted difference-of-union formula on A-4 fails for empty indices.
Each counterexample and corrected result has its own entry.
See [the manifest](coverage/manifest.json) and [issues](coverage/issues.json).
