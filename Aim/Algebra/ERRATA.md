# Algebraic operations: errata and coverage review

Date: 4 December 2026.

This document records a focused comparison of the project's elementary
algebraic operations with Mathlib. It distinguishes API limitations, missing
statements, learner proof holes, and deliberate differences. It is not an
exhaustive audit, a claim that existing mathematics is false, or authorization
to implement the recommendations. Learner proofs remain the learner's work.

The related backlog item is [ALG-001](../../TODO.md#alg-001--the-algebra-hooked-up-to-the-number-systems),
which remains deferred with its existing completion condition and revisit trigger.
The existing [statement worklist](OrderedField_Lemmas.md) remains the detailed
subject plan; this review does not replace it.

## E-01 — Named law access requires unnecessary assumptions

Evidence: [operation laws](Laws/Operation.lean) and
[operation theorems](Theorems/Operation.lean).

| Declaration | Current limitation | Recommended correction |
|---|---|---|
| `zero_add` | Assumes `IsAddComm` in addition to `IsZeroAdd`. | Expose the identity directly from `IsZeroAdd`. |
| `add_zero` | Derives a right identity from commutativity and a left identity, even when the caller already has `IsAddZero`. | Separate direct law access from the theorem deriving the law. |
| `add_left_cancel`, `add_right_cancel` | Require negation and group-like laws despite the existing cancellation classes. | Let the public cancellation lemmas use their respective cancellation classes. Keep separate derivations of those classes from inverse laws. |
| `mul_one`, `add_mul` | Similarly serve as derivations from commutativity and the opposite-side law. | Provide direct access from `IsMulOne` and `IsAddMul`, preserving the derivations under distinct names if needed. |

These laws are not unavailable: callers can already use the class projections,
such as `IsAddLeftCancel.add_left_cancel`. The defect is inconsistent convenience
and generality of the short theorem names. Natural numbers should not need
negation to use the short cancellation names.

Any refactor must avoid defining a law instance using a wrapper that itself
requires that same instance. Preserve the independent derivation first.

**Status, 4 December 2026: corrected for the laws of addition, on the
user's instruction, and for nothing else.** In
[operation theorems](Theorems/Operation.lean) the short names `add_zero`,
`zero_add`, `add_left_cancel` and `add_right_cancel` now ask only for
their law class. The derivations keep their proofs under new names,
`add_zero_of_add_comm`, `add_left_cancel_of_add_neg` and
`add_right_cancel_of_add_neg`, and each instance cites its derivation, so
no instance is defined through a name that needs it. `mul_one` and
`add_mul` are unchanged. Evidence: `lake build` passes; the three uses of
the short names outside that file compile unchanged; and
[tests/Algebra.lean](../../tests/Algebra.lean) and
[tests/NaturalNumbers.lean](../../tests/NaturalNumbers.lean) check that the
short names apply to a structure with the law alone, to a field, and to
the natural numbers without negation.

**Status, 15 December 2026: corrected for `mul_one`, `add_mul` and
`neg_add_cancel` as well**, on the user's instruction (ALG-005, step 1).
Each short name asks only for its class (`IsMulOne`, `IsAddMul`,
`IsNegAddCancel`); the derivations are `mul_one_of_mul_comm`,
`add_mul_of_mul_comm` and `neg_add_cancel_of_add_comm`, and each instance
cites its derivation. The laws that are never derived have short names
too: `add_assoc`, `add_comm`, `mul_assoc`, `mul_comm`, `one_mul`,
`mul_add`, `add_neg_cancel`, `mul_inv_cancel₀`. Not changed:
`inv_mul_cancel`, the group law with `*`, still assumes commutativity.
Evidence: `lake build` passes with no use site changed, and
[tests/Algebra.lean](../../tests/Algebra.lean) applies each short name to
a structure with the law alone.

## E-02 — Some results are stated above their natural algebraic level

| Declaration | Current assumption | Appropriate generality |
|---|---|---|
| `neg_add_rev` | Includes additive commutativity. | An additive group suffices for `-(a + b) = -b + -a`. |
| `mul_zero`, `zero_mul` | `Field`. | Direct access from the absorbing-element laws; separate derivations from suitable distributivity and additive cancellation laws. |
| `neg_mul`, `mul_neg` | `Field`. | Ring-level laws suffice; multiplicative commutativity and division are unnecessary. |
| `mul_sub`, `sub_mul` | `Field`. | Ring-level laws and the definition of subtraction suffice. |

Evidence: [operation theorems](Theorems/Operation.lean) and
[field theorems](Theorems/Field.lean).

Do not simply delete assumptions from existing proofs. Some proofs currently
use commutativity and would need to be reorganized. Where a group or ring bundle
is not yet available, the project-owned individual laws can express the needed
hypotheses.

Mathlib's [group definitions][groups] distinguish groups from commutative groups
and derive cancellation at the group level. This is a useful comparison of
generality, not a proposal to import Mathlib.

## E-03 — Elementary statement families are incomplete

The following statements were not found as Lean declarations in `Aim/Algebra`
during this review. Proposed names are descriptive, not a verified promise of
exact name or argument-order compatibility with Mathlib.

| Family | Missing statements worth considering |
|---|---|
| Subtraction identities | `a - 0 = a`; `0 - a = -a`. |
| Negation injectivity | `-a = -b ↔ a = b`. |
| Cancellation equivalences | `a + b = a + c ↔ b = c`; `b + a = c + a ↔ b = c`. |
| Rearrangement | `a + (b + c) = b + (a + c)` and the right-sided and multiplicative variants, under associativity and commutativity. |
| Inverse identities | `1⁻¹ = 1`; `a ≠ 0 → (a⁻¹)⁻¹ = a`. |
| Division identities | `a / 1 = a`; `a ≠ 0 → a / a = 1`. |
| Signs of products | `(-a) * (-b) = a * b`. |
| Zero products | `a * b = 0 ↔ a = 0 ∨ b = 0`, under field or suitable no-zero-divisors hypotheses. |
| Division over addition | `(a + b) / c = a / c + b / c`. No nonzero hypothesis is needed for this identity. |

Several already occur in the [statement worklist](OrderedField_Lemmas.md).
In [Theorems/Field.lean](Theorems/Field.lean), `mul_eq_zero_iff` and `add_div`
are English exercises in comments, not callable Lean declarations. Treat them
as existing exercises awaiting formalization, not newly discovered commitments.

Mathlib's [basic group library][group-basic] supplies rearrangement families;
its [multiplication-with-zero definitions][zero] supply cancellation and
zero-product results under explicit hypotheses.

## E-04 — Intermediate structures remain incomplete

[Monoid.lean](Structures/Monoid.lean) supplies additive and multiplicative
semigroups and monoids, including additive cancellation in a commutative monoid.
[Semiring.lean](Structures/Semiring.lean) supplies `CommSemiring`.
[Field.lean](Structures/Field.lean) lists a field's individual laws directly.

The full project-owned progression through groups, abelian groups, semirings,
rings, commutative rings and integral domains is not yet implemented. This
limits where generic theorems can be placed, but is existing architecture work,
not a reason to begin deferred work during this review.

## E-05 — Inverse at zero is an intentional difference

Our field axioms leave `0⁻¹` unconstrained. Mathlib's `GroupWithZero` includes
`0⁻¹ = 0`; see its [definition][zero].

Do not mechanically transfer unconditional inverse or division identities.
For example, inverse involution is valid here with a nonzero hypothesis;
`0⁻¹ = 0` is not a consequence of the current contract. Conversely, a denominator
need not be nonzero for an identity that follows solely from multiplication by
its inverse and distributivity, such as `add_div`.

## E-06 — Statement coverage and proof completion are different

Source counts from `python scripts/proof_status.py --folder Algebra --files`:

| File | Counted declarations without explicit holes | With `sorry` or `admit` |
|---|---:|---:|
| `Theorems/Operation.lean` | 46 | 0 |
| `Theorems/Field.lean` | 13 | 0 |
| `Theorems/OrderedField/` (formerly `OrderedField.lean`) | 6 | 45 |
| All of `Aim/Algebra` | 81 | 75 |

These counts include instances and smoke-test theorems. They exclude statements
that exist only in comments and do not measure transitive dependence on proof
holes. No fresh Lean build was run for this comparison; the counts do not
certify compilation. Existing ordered-field proof holes are learner exercises,
not missing theorem statements.

## Recommended order when implementation is authorized

1. Separate direct law access from derivations of law instances.
2. Generalize existing results to the laws they actually need.
3. Fill the small identity, equivalence, and rearrangement families as needed.
4. Integrate the intermediate bundles with the existing ALG-001 work.

Keep results in their relevant algebra files. An undifferentiated `Extras.lean`
would make the dependency order and search locations less clear.

## Comparison sources

The following live Mathlib documentation was consulted on 4 December 2026.
It is not pinned to a repository commit and may change.

- [Group definitions and basic cancellation][groups].
- [Basic group rearrangement and calculation lemmas][group-basic].
- [Multiplication with zero, cancellation, and zero-product laws][zero].
- [Basic ring results][rings].

[groups]: https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Group/Defs.html
[group-basic]: https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Group/Basic.html
[zero]: https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/GroupWithZero/Defs.html
[rings]: https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Ring/Basic.html
