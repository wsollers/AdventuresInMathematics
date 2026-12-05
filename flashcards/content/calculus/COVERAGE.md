# Calculus I theory coverage

Completed 2 December 2026: 239 new cards in 15 sets, added to the 285 existing
reference cards. At that milestone, the calculus collection contained 524 cards and the whole app
contained 1,148. On 4 December 2026, 83 reference cards were added for 15°
angle increments, exact sine/cosine values, and unit-circle arc length; the
calculus collection now contains 607 cards. Every card remains immediately available.

The scope is single-variable real Calculus I through definite integration and
the fundamental theorem, plus the requested Taylor and higher-derivative material.
This is a coverage index for that syllabus, not a claim to enumerate every theorem
in analysis or every topic sometimes taught in Calculus II. Full convergence-test
theory, improper integration, multivariable calculus, and differential equations
are outside this expansion. Existing formula cards remain in their original sets.

| Set | Cards | Definition/theorem coverage |
| --- | ---: | --- |
| [Limits](limit-theory.json) | 22 | Accumulation points; epsilon–delta, one-sided and infinite limits; limits at infinity; uniqueness, local properties, sequential criterion, negation; asymptotes |
| [Limit laws](limit-rules.json) | 16 | Linearity, products, quotients, powers/roots, absolute value, order, squeeze, composition; cancellation, rational limits, indeterminate forms |
| [Continuity](continuity-theory.json) | 22 | Point and interval continuity; discontinuity types; algebra/composition; IVT, root existence, EVT, boundedness; inverse continuity; uniform continuity and compact intervals |
| [Derivative definitions](derivative-definitions.json) | 15 | Secants, both derivative limits, one-sided derivatives, tangent/normal, differentiability, linearization, little-o, differentials; corners/cusps/vertical tangents |
| [Differentiation](differentiation-theory.json) | 15 | Constant, linearity, product, quotient, chain and inverse rules with hypotheses; implicit/logarithmic differentiation; real powers; inverse cotangent/secant/cosecant conventions and derivatives |
| [Derivative theorems](derivative-theorems.json) | 12 | Differentiability implies continuity; Fermat, Rolle, MVT, Cauchy MVT; constant/equal derivative corollaries; derivative bounds, Lipschitz bound; Darboux; discontinuous derivatives |
| [Higher derivatives](higher-derivatives.json) | 9 | Second/nth derivative; C^n and smoothness; motion and speed; Leibniz rule; nth derivatives of powers/exponentials |
| [Extrema/tests](extrema-tests.json) | 19 | Local/global/strict extrema, critical/stationary points; strict/weak monotonicity; first and second derivative tests; closed-interval and unbounded-domain optimization |
| [Concavity](concavity.json) | 12 | Convex/concave/strict definitions; first/second derivative characterizations; tangent bounds; inflection definition, sufficient test, necessary condition and counterexamples |
| [L’Hôpital](lhopital.json) | 13 | Zero and infinite quotient forms, one-sided/infinite approaches, repeated application, products/differences/powers, failure of converses, worked limits and growth comparisons |
| [Taylor](taylor-theory.json) | 21 | Taylor/Maclaurin polynomial, derivative matching, remainder, Lagrange/integral/Peano forms and error bound; series, analyticity, radius, termwise operations; smooth counterexample; even/odd higher-derivative tests |
| [Applications](derivative-applications.json) | 18 | Related rates, optimization, linearization error, relative error; Newton iteration and local convergence/failure; bisection guarantee; curve sketching; worked extrema and rectangle/box/cylinder/distance/profit optimization |
| [Rule applications](derivative-rule-applications.json) | 17 | Worked linearity, product, quotient, chain/nested chain, reciprocal, log, inverse and inverse-trig rules; implicit first/second derivatives; variable powers; second derivatives and Leibniz |
| [Integral definitions](integral-definitions.json) | 12 | Antiderivatives, partitions/mesh, tagged sums, Riemann definition, Darboux sums/criterion, orientation, signed area, average value, accumulation, quadrature sums, displacement/distance |
| [Integral theorems](integral-theorems.json) | 16 | Continuous/monotone/piecewise integrability; linearity, additivity, comparison/bounds; FTC I/II and local version; net change, integral MVT, variable bounds, substitution, integration by parts |

## Reading references and conventions

The cards use original recall prompts and statements of mathematical facts.
Their reference links point to related textbook discussion, not quoted text or
formal proofs. The main syllabus reference is OpenStax, *Calculus Volume 1*,
[chapters 2](https://openstax.org/books/calculus-volume-1/pages/2-key-concepts),
[3](https://openstax.org/books/calculus-volume-1/pages/3-key-concepts),
[4](https://openstax.org/books/calculus-volume-1/pages/4-key-concepts), and
[5](https://openstax.org/books/calculus-volume-1/pages/5-key-concepts).
Taylor and power-series material is cross-checked against *Calculus Volume 2*,
[6.1](https://openstax.org/books/calculus-volume-2/pages/6-1-power-series-and-functions),
[6.2](https://openstax.org/books/calculus-volume-2/pages/6-2-properties-of-power-series),
and [6.3](https://openstax.org/books/calculus-volume-2/pages/6-3-taylor-and-maclaurin-series).
Additional rigorous context is Jiří Lebl, *Basic Analysis I*:
[uniform continuity](https://www.jirka.org/ra/html/sec_unifcont.html),
[mean-value and Darboux theorems](https://www.jirka.org/ra/html/sec_mvt.html),
[Taylor's theorem](https://www.jirka.org/ra/html/sec_taylor.html), and
[the Riemann integral](https://www.jirka.org/ra/html/sec_rint.html).

- Statements include sufficient hypotheses; a stronger smoothness assumption
  may be used rather than the weakest possible version.
- Strict monotonicity is distinguished from nondecreasing/nonincreasing.
- Local extrema use the relative domain; interior derivative tests require
  an interior point. Global optimization checks endpoints separately.
- Convexity uses the chord inequality. Inflection requires continuity and a
  genuine change of concavity; no finite derivative is required there.
- Inverse-trig branch choices are stated explicitly. Trigonometric calculus
  uses radians.
- Taylor polynomials and Taylor-series equality are different claims. Smoothness
  alone does not justify a convergent representation.

## Validation

`theory.py` is the editable source. `generate.py` emits the cards and manifests;
`../build_curriculum.py` assigns each card exactly once to navigation. New theory
uses stages 100–114, preserving the original calculus and geometry stage values.
Tests check the named syllabus anchors, unique IDs, complete navigation,
immediate availability, textbook-link rendering, legacy progress preservation,
and every TeX expression with KaTeX. These checks do not constitute Lean proofs
or automated mathematical verification. No Lean declarations were changed.
