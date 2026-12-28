
# The star format: the basic lemmas of one operation, proved once

**A design, written 16 December 2026. Deferred.** Nothing under `Aim/` was
changed for it. Backlog item:
[ALG-007](../TODO.md#alg-007--the-star-format-basic-lemmas-of-one-operation-proved-once).
The code of this design compiles today as a sketch:
[sketches/Star.lean](sketches/Star.lean).

**Moved since, 27 December 2026.** The general laws are now in
[Operations/Interface/Properties.lean](../Aim/Algebra/Operations/Interface/Properties.lean)
and `Aim/Algebra/Elements/`. `addition X` and `multiplication X`, and the
theorems that say a law class is a general law, are in
[Aim/Algebra/Arithmetic/](../Aim/Algebra/Arithmetic/ArithmeticAggregator.lean).
The sketch does not compile against the library as it is now: it declares
`IsLeftInverse`, `IsRightInverse`, `IsInverse` and `IsCancellable`, and the
library has had those names since 26 December 2026. The text below is as
written on 16 December 2026.

It builds on two files of the library and repeats neither:

- [Aim/Algebra/Laws/Operation.lean](../Aim/Algebra/Laws/Operation.lean):
  `BinaryOperation X`, the general laws (`op.Associative`,
  `op.IsIdentity e`, ...), and the operations `addition X` and
  `multiplication X`.
- [Aim/Algebra/Theorems/BinaryOperation.lean](../Aim/Algebra/Theorems/BinaryOperation.lean):
  the theorems of any operation that exist today (`IsIdentity.unique`,
  `IsAbsorbing.unique`) and the theorems that say a law class is a
  general law (`isAddIdentity_iff`, ...).

## Asked for

The user, 16 December 2026:

- of Mathlib's `to_additive`: "I am envious of that. I'd love to just have
  the theorems in generic "star" format and then have that for mult and
  addition."
- of the scope: "I would "star" the fundamental lemmas in + and *. It
  would be easy to run away with it. But i think the basic is probably
  where the boundary might exist. But we'll see."
- of the notation: "a ⋆ b, shared binders".
- of the timing: "Lets fully design it and add it as a todo design for
  once we start sequences. Lets focus on getting proof debt complete".

## What it is

A theorem is written once, for any operation `op`, with the symbol `⋆`
and with no `+` and no `*`. Addition and multiplication are two cases of
it. Each case is one line.

```lean
-- once
theorem IsGroup.inv_inv {e : X} {inv : X → X}
    (h : op.IsGroup e inv) (a : X) : inv (inv a) = a := by ...

-- the two cases
theorem neg_neg {X : Type u} [AddGroup X] (a : X) : - -a = a := by
  exact isGroup_addition.inv_inv a

theorem inv_inv {X : Type u} [Group X] (a : X) : a⁻¹⁻¹ = a := by
  exact isGroup_multiplication.inv_inv a
```

It is not `to_additive`. With `to_additive` a theorem is written with `*`
and a program writes the `+` copy. Here the theorem is written with
neither, and no program is needed. The cost is that each case is typed by
hand.

## Decided

| Point | Decision | By |
|---|---|---|
| Scope | The basic lemmas of one operation: semigroup, monoid, group. No more until a need shows. | the user, 16 December 2026 |
| Symbol | `a ⋆ b`, declared `local infixl:70 " ⋆ " => op` | the user, 16 December 2026 |
| Binders | The star lemmas take `{X : Type u} {op : BinaryOperation X}` from one `variable` line. This is an exception to the rule that every theorem writes `{X : Type u}` itself, for these two names only. `e`, `inv` and the hypotheses stay on each theorem. | the user, 16 December 2026 |
| Timing | Deferred until work on sequences starts. Proof debt first. | the user, 16 December 2026 |

Why the binders are shared: the local `⋆` names the `op` of the
`variable` line. A theorem that writes its own `{op : BinaryOperation X}`
is not seen by it. Checked: the statement fails with "expected to have
type X✝". The other way out, `a ⋆[op] b` with own binders, also compiles
and was not chosen.

## The boundary

| Level | Laws | Serves in a field |
|---|---|---|
| Associative, commutative operation | `op.Associative`, `op.Commutative` | `+` and `*` |
| Monoid | `op.IsMonoid e` | `+` and `*` |
| Group | `op.IsGroup e inv` | `+` only |

- `*` of a field is a monoid and not a group: `0` has no inverse. So the
  group lemmas give a field its `+` cases only.
- A monoid lemma can still reach `*` of a field with `a ≠ 0` as a
  hypothesis. In the sketch, `a ≠ 0 → a * b = 1 → a⁻¹ = b` is one line
  from `left_inv_eq_right_inv` and `inv_mul_cancel₀`.
- The `*` cases of the group lemmas are for `Group`. Nothing in the
  project is a `Group` today (text search, 16 December 2026).
- Not in the star format: any lemma of two operations and an order. In a
  field `a ≤ b + a ↔ 0 ≤ b` holds for every `a`, and `a ≤ b * a ↔ 1 ≤ b`
  needs `0 < a`. They are not one theorem.

## Part 1. General laws to add

To [Laws/Operation.lean](../Aim/Algebra/Laws/Operation.lean), in the
namespace `Aim.BinaryOperation`, beside the general laws that are there.

| General law | Says | The class it is |
|---|---|---|
| `op.IsLeftInverse e inv` | `op (inv a) a = e` | `IsNegAddCancel`, `IsInvMul` |
| `op.IsRightInverse e inv` | `op a (inv a) = e` | `IsAddNegCancel`, `IsMulInv` |
| `op.IsInverse e inv` | both | `IsAddInverse`, `IsMulInverse` |
| `op.IsLeftCancel` | `op a b = op a c → b = c` | `IsAddLeftCancel` |
| `op.IsRightCancel` | `op b a = op c a → b = c` | `IsAddRightCancel` |
| `op.IsCancellable` | both | `IsCancellable` |

Two bundles of laws, each a `structure` in `Prop`:

| Bundle | Fields | The noun it is |
|---|---|---|
| `op.IsMonoid e` | `assoc : op.Associative`, `identity : op.IsIdentity e` | `AddMonoid`, `Monoid` |
| `op.IsGroup e inv` | extends `op.IsMonoid e`; `inverse : op.IsInverse e inv` | `AddGroup`, `Group` |

No bundle for a commutative monoid or a commutative group. A lemma that
needs commutativity takes `(hc : op.Commutative)` as one more hypothesis.

This closes a gap the laws file names in its header: "The inverse and
cancellation laws have no general form written yet".

## Part 2. The star lemmas

Nineteen, each proved once in the sketch. To
[Theorems/BinaryOperation.lean](../Aim/Algebra/Theorems/BinaryOperation.lean),
in one section that opens with the `variable` line and the `⋆`.

| Star lemma | Hypotheses | Statement |
|---|---|---|
| `Associative.op_left_comm` | associative, commutative | `a ⋆ (b ⋆ c) = b ⋆ (a ⋆ c)` |
| `Associative.op_right_comm` | associative, commutative | `a ⋆ b ⋆ c = a ⋆ c ⋆ b` |
| `Associative.op_op_op_comm` | associative, commutative | `(a ⋆ b) ⋆ (c ⋆ d) = (a ⋆ c) ⋆ (b ⋆ d)` |
| `IsLeftInverse.isInverse_of_commutative` | left inverse, commutative | `op.IsInverse e inv` |
| `IsLeftCancel.isCancellable_of_commutative` | left cancel, commutative | `op.IsCancellable` |
| `IsMonoid.left_inverse_eq_right_inverse` | monoid | `c ⋆ a = e → a ⋆ b = e → c = b` |
| `IsGroup.left_cancel` | group | `a ⋆ b = a ⋆ c → b = c` |
| `IsGroup.right_cancel` | group | `b ⋆ a = c ⋆ a → b = c` |
| `IsGroup.isCancellable` | group | `op.IsCancellable` |
| `IsGroup.eq_inv_of_op_eq_identity` | group | `a ⋆ b = e → b = inv a` |
| `IsGroup.inv_inv` | group | `inv (inv a) = a` |
| `IsGroup.inv_identity` | group | `inv e = e` |
| `IsGroup.inv_inj` | group | `inv a = inv b ↔ a = b` |
| `IsGroup.inv_op_rev` | group | `inv (a ⋆ b) = inv b ⋆ inv a` |
| `IsGroup.inv_op` | group, commutative | `inv (a ⋆ b) = inv a ⋆ inv b` |
| `IsGroup.inv_op_cancel_left` | group | `inv a ⋆ (a ⋆ b) = b` |
| `IsGroup.op_inv_cancel_left` | group | `a ⋆ (inv a ⋆ b) = b` |
| `IsGroup.op_inv_cancel_right` | group | `a ⋆ b ⋆ inv b = a` |
| `IsGroup.inv_op_cancel_right` | group | `a ⋆ inv b ⋆ b = a` |

**How a star lemma is named.** Take Mathlib's name for the `*` case and
write `op` for `mul`, `identity` for `one`, and keep `inv`. So
`mul_inv_rev` gives `inv_op_rev` and `inv_one` gives `inv_identity`. The
name is in the namespace of its first hypothesis, so that `h.inv_inv a`
reads from `h : op.IsGroup e inv`.

The two that exist today, `IsIdentity.unique` and `IsAbsorbing.unique`,
are star lemmas already. They are written with `op a b`; they can be
rewritten with `⋆` when the section is made, with no change of name.

## Part 3. The classes are the laws, and `+` and `*` are cases

Eight theorems, to the same file.

| Theorem | Statement |
|---|---|
| `isAddInverse_iff` | `IsAddInverse X ↔ (addition X).IsInverse 0 (fun a => -a)` |
| `isMulInverse_iff` | `IsMulInverse X ↔ (multiplication X).IsInverse 1 (fun a => a⁻¹)` |
| `isCancellable_iff` | `IsCancellable X ↔ (addition X).IsCancellable` |
| `isMonoid_addition` | `(addition X).IsMonoid 0` |
| `isMonoid_multiplication` | `(multiplication X).IsMonoid 1` |
| `isGroup_addition` | `(addition X).IsGroup 0 (fun a => -a)` |
| `isGroup_multiplication` | `(multiplication X).IsGroup 1 (fun a => a⁻¹)` |
| `isCancellable_of_addGroup` | `[AddGroup X] → IsCancellable X` |

**The four "is a case" theorems ask for the laws, not for a noun.**
`isGroup_addition` assumes `[IsAddAssoc X] [IsZeroAdd X] [IsAddZero X]
[IsNegAddCancel X] [IsAddNegCancel X]`. A noun has those laws, so the
theorem serves `[AddGroup X]`. A lemma stated law by law has them too,
some through the instances of
[Theorems/Operation.lean](../Aim/Algebra/Theorems/Operation.lean) that
give one side from the other under commutativity. So a lemma keeps its
statement and can still be a case. Checked in the sketch with the
hypotheses of `neg_add_rev`.

`isCancellable_of_addGroup` is new mathematics for the project: today
cancellation is an instance for an abelian group only
([Theorems/Group.lean](../Aim/Algebra/Theorems/Group.lean)). The star
lemma gives it with no commutativity. Whether it becomes an instance is
decided when it goes in.

## Part 4. The cases

Thirty-two in the sketch, sixteen for `+` and sixteen for `*`, under
Mathlib's names (each looked up in the pinned Mathlib). The column "today"
is the state of that name in the project on 16 December 2026.

| Star lemma | `+` case | Today | `*` case | Today |
|---|---|---|---|---|
| `op_left_comm` | `add_left_comm` | hole, `Theorems/Operation.lean` | `mul_left_comm` | proved, `Multiplication/Rules.lean` |
| `op_right_comm` | `add_right_comm` | hole, `Theorems/Operation.lean` | `mul_right_comm` | hole, `Theorems/Field.lean` |
| `op_op_op_comm` | `add_add_add_comm` | hole, `Theorems/Operation.lean` | `mul_mul_mul_comm` | hole, `Theorems/Field.lean` |
| `left_inverse_eq_right_inverse` | `left_neg_eq_right_neg` | none | `left_inv_eq_right_inv` | none |
| `left_cancel` | `add_left_cancel` | the law `IsAddLeftCancel`; a theorem for the natural numbers | `mul_left_cancel` | none |
| `right_cancel` | `add_right_cancel` | the law `IsAddRightCancel`; a theorem for the natural numbers | `mul_right_cancel` | none |
| `eq_inv_of_op_eq_identity` | `eq_neg_of_add_eq_zero_right` | none | `eq_inv_of_mul_eq_one_right` | hole, for a field |
| `inv_inv` | `neg_neg` | proved | `inv_inv` | hole, for a field, with `a ≠ 0` |
| `inv_identity` | `neg_zero` | proved | `inv_one` | hole, for a field |
| `inv_inj` | `neg_inj` | hole | `inv_inj` | none |
| `inv_op_rev` | `neg_add_rev` | proved | `mul_inv_rev` | none |
| `inv_op` | `neg_add` | none | `mul_inv` | hole, for a field, with `a ≠ 0`, `b ≠ 0` |
| `inv_op_cancel_left` | `neg_add_cancel_left` | hole | `inv_mul_cancel_left` | none |
| `op_inv_cancel_left` | `add_neg_cancel_left` | hole | `mul_inv_cancel_left` | none |
| `op_inv_cancel_right` | `add_neg_cancel_right` | hole | `mul_inv_cancel_right` | none |
| `inv_op_cancel_right` | `neg_add_cancel_right` | hole | `inv_mul_cancel_right` | none |

Three things follow from the table.

1. **Ten statements that are holes today are cases.** Eight for `+` in
   `Theorems/Operation.lean` (`add_left_comm`, `add_right_comm`,
   `add_add_add_comm`, `neg_inj` and the four `..._cancel_left` and
   `..._cancel_right`), and two for `*` of a field (`mul_right_comm`,
   `mul_mul_mul_comm`). Each was checked in a throwaway file on 16
   December 2026: the star lemma proves the statement as it stands, in
   one line. These holes are the learner's. The star format does not
   fill them; see "Open", point 1.
2. **The field's own `*` lemmas are not group cases.** `inv_inv`,
   `inv_one`, `mul_inv` and `eq_inv_of_mul_eq_one_right` in
   `Theorems/Field.lean` are statements about a field, where `0` has no
   inverse. Their names are also the names Mathlib gives the group
   cases. So the `*` group cases cannot be written under those names
   beside them; see "Open", point 2.
3. **Three `+` names and nine `*` names are new** and clash with
   nothing: `left_neg_eq_right_neg`, `eq_neg_of_add_eq_zero_right`,
   `neg_add`; and `left_inv_eq_right_inv`, `mul_left_cancel`,
   `mul_right_cancel`, `inv_inj`, `mul_inv_rev` and the four
   `..._cancel_left` and `..._cancel_right` for `*`. For
   `add_left_cancel` and `add_right_cancel` see "Open", point 3.

## What works, what costs

Checked in the sketch.

- `exact` sees through `addition X` to `+`. No unfolding is written.
- A named case rewrites in a goal written with `+`: `rw [neg_neg]`.
- A star lemma rewrites directly in a goal written with `+`:
  `rw [isGroup_addition.inv_inv]`. So a case need not be named to be
  used.
- Every `+` case holds in a field, since a field is an `AddCommGroup`.
- The group cases need no commutativity.

Costs.

- **The InfoView does not show `⋆`.** A goal reads
  `inv (op a b) = op (inv b) (inv a)`. The symbol is for writing the
  statement. A display rule to print it back was not tried.
- **Each named case is typed by hand.** Only a program removes that, and
  none is planned.
- **Two ways to say one law.** A proof in the library cites the class
  (`IsAddZero.add_zero`); a star proof cites the field of the bundle
  (`h.identity.2`). The theorems of Part 3 are the bridge.

## Files, when it goes in

| What | Where |
|---|---|
| Part 1: laws and bundles | [Aim/Algebra/Laws/Operation.lean](../Aim/Algebra/Laws/Operation.lean); its header table gains the general form of the inverse and of cancellation |
| Part 2: star lemmas | [Aim/Algebra/Theorems/BinaryOperation.lean](../Aim/Algebra/Theorems/BinaryOperation.lean), one section |
| Part 3: the eight theorems | the same file; its header table gains the rows |
| Part 4: cases with new names | [Aim/Algebra/Theorems/Group.lean](../Aim/Algebra/Theorems/Group.lean) |
| The symbol `⋆` and the exception to the binder rule | [Aim/Common/conventions.json](../Aim/Common/conventions.json), then `python scripts/build_notation.py` |
| Tests | `tests/Star.lean`, from Part 5 of the sketch |

## Order of work

Each step leaves the library building.

1. Part 1. Done when the six laws and two bundles are in the laws file
   and `lake build` succeeds.
2. Part 2. Done when the nineteen star lemmas are in, with no `sorry`.
3. Part 3. Done when the eight theorems are in and `#laws` shows no open
   proof under them.
4. Part 4, new names only: `left_neg_eq_right_neg`,
   `left_inv_eq_right_inv`, `eq_neg_of_add_eq_zero_right`, `neg_add`.
   The eight new `*` group cases wait for a first `Group` ("Open",
   point 2).
5. The convention and the tests. Done when `tests/Star.lean` compiles
   and `python scripts/check_conventions.py` passes.
6. The decisions of "Open", each recorded here.

No existing lemma is changed by steps 1 to 5.

## Open

1. **The ten holes that are cases.** Three choices for each: he proves
   it the long way and it stays; he proves it and the proof is then
   replaced by the one-line case; or the one-line case is accepted as
   the proof. AGENTS.md keeps a proof hole for the learner unless he
   says otherwise, so the default is the first.
2. **The `*` group cases.** No `Group` exists in the project, and four
   of the names are held by field lemmas. Proposal, not decided: write
   no `*` group case until a `Group` is declared; until then
   `isGroup_multiplication` and the star lemmas are enough.
3. **`add_left_cancel` and `add_right_cancel` as theorems.** Today the
   general fact is the law of a class, and the two theorem names are
   used for the natural numbers in the namespace `Aim.NaturalNumbers`.
4. **A display rule for `⋆`** in the InfoView. Not tried.
5. **Whether `isCancellable_of_addGroup` is an instance.**
6. **The next level.** A star format for two operations (a ring:
   `mul.DistributiveOver add`) has the general law written and one
   theorem, `LeftDistributiveOver.distributiveOver_of_commutative`.
   Nothing more is designed. He expects the boundary at the basic
   level: "But we'll see."

## Checked

On 16 December 2026, Lean `v4.32.1`:

- `lake env lean architecture/sketches/Star.lean`: no error, no warning,
  no `sorry`. It holds Parts 1 to 4 and, as Part 5, the field examples
  and one lemma stated law by law.
- The ten statements of "Part 4", point 1: each compiled as a one-line
  case in a throwaway copy of the sketch. The copy is deleted.
- Not checked: any of it under `Aim/`; the display rule; the cases
  against a `Group`, since none exists.
