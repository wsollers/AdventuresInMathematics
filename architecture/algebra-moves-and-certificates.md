# Algebra: Moves, Operation Certificates and a Small Reorganization

Recorded on 8 December 2026 at the user's request, so that the idea is not
lost: "we will modify it considerably before implementing but I want it
recorded in case i get side tracked". This file is a snapshot of a
discussion. It does not authorize any Lean file, no file under `Aim/` was
changed for it, and it has no backlog item of its own.

**Sources.** Two conversations the user had with Claude on the web on
8 December 2026, which he supplied as transcripts (they are not in the
repository); the Claude doc *AIM Volume: Arithmetic — Structure Ladder*
written in the first of them; and
[arithmetic-structure-ladder.md](arithmetic-structure-ladder.md), which the
web session pushed as commit `f3de944`. The web sessions read the repository
at commit `82868e3` but not its design notes or `TODO.md` in full, so parts of
what they proposed repeat or contradict what is already here. This note
records how the concept fits the repository as it stood at `f3de944`.

**What was compiled.** The sketch in Part 1 compiled as one scratch file
against the project (Lean 4.32.1, `lake env lean`), with four statements
left as `sorry`. Nothing in Parts 2 and 3 was compiled.

## Said by the user

About the two conversations, on 8 December 2026:

- "Now not everything it wanted to do is doable or should be done. but the
  concept. The moves, the seperation of things, the reorganizing of algebra
  slight. defining the certificates for the arithmetic operations and
  showing they are satisfied (even tho mostly rfl or trivial but it keeps us
  honest and will map back to my notes.)"

In the conversations themselves (from the transcripts):

- "I am struggling during proofs of knowing what theorems are available for
  arithmetic proofs."
- "My brain has been trained on coarse algebra. And it would be nice to have
  like: move term and cancel like(just example) set of things. Isolate term
  etc."
- "Different structure enable different moves."
- On notes about constructing number systems: "this is the level of info I
  want to include. Not just the def because the def is dealing with some that
  is. As opposed to constructing and we might get it wrong."
- On stating Landau's Theorem 4 with open proofs: "Im fine if we have it but
  its sorry."

Everything below is Claude's reading of the repository and Claude's
recommendation. The user has not confirmed any of it.

## Part 1. Certificates for the arithmetic operations

### The definition and the template

From the second conversation, in textbook form:

> An *addition* on `X` is a binary operation on `X`: a function
> `+ : X × X → X`.

To show that a proposed rule is an addition is to show that it is such a
function. Three checks verify that: the rule is **total** (an answer for
every pair), **single-valued** (one answer for each pair) and **closed**
(the answer is in `X`). Each algebraic law is a separate theorem after that.

The template for the notes on a constructed number system, one copy for each
operation:

1. **Rule.** The proposed method, stated exactly.
2. **Operation certificate.** Total, single-valued, closed; or cited from a
   theorem. Each system has its own hazard: recursion for the natural
   numbers, representatives for the integers and the rationals, the choice
   of a Cauchy sequence or a cut for the reals.
3. **Identification.** The rule meets the conditions that define the
   operation of that system, and only one operation does.
4. **Laws.** One theorem for each law.
5. **Non-example.** A rule that fails step 2 or step 3.

### Where each step stands for `+` on the natural numbers

| Step | In the repository at `f3de944` |
| --- | --- |
| 1. Rule | The contract [NaturalNumbers.lean](../Aim/NumberSystems/NaturalNumbers/Interface/NaturalNumbers.lean) carries `+` with `add_base` and `add_succ`; a construction supplies the operation. |
| 2. Operation certificate | Not stated for `+`. The two theorems it needs exist and are proved: `graph_total` and `graph_singleValued` in [Graph.lean](../Aim/Functions/Theorems/Graph.lean). On a type, "closed" is the type of the function. |
| 3. Identification, uniqueness | Not stated (Landau, Theorem 4, part A). |
| 3. Identification, existence on any Peano system | Not stated (Theorem 4, part B). `recursion` in [Recursion.lean](../Aim/PeanoSystem/Theorems/Recursion.lean) is a `sorry`, and its uniqueness half is a comment. |
| 4. Laws | Proved for `+`; the certificate [AddCancelCommMonoid.lean](../Aim/NumberSystems/NaturalNumbers/Satisfies/AddCancelCommMonoid.lean) exists (ALG-001). |
| 5. Non-example | Not written. |

Three facts bear on this.

- **Stating Theorem 4 is already decided.** NAT-001, decision 10: "the
  contract carries `+` and `·`, the construction supplies them, and
  Theorems 4 and 28 are kept as existence and uniqueness theorems, not as
  the definitions". NAT-001 also records that both parts of Theorem 4 were
  proved in a scratch file on 3 December 2026. They were never put in the
  repository.
- **The contract's docstring is ahead of the code.** It says "Landau's
  theorem is proved about it". Nothing states that theorem yet.
- **The web session's four stubs are not here.** It wrote `add_unique`,
  `op_eq_add`, `exists_add_function` and `exists_add_operation` in its own
  copy and could not push them.

### Sketch (compiled, four statements open)

`addRelation` reads `+` as a relation from pairs to elements, so that the
certificate is said with the project's own `Total` and `SingleValued`.
`twoAnswers` is the dice example reduced to two faces: every pair is related
to `0` and to `1`.

```lean
import Aim.Functions.Theorems.Graph
import Aim.NumberSystems.NaturalNumbers.Theorems.Addition
import Aim.PeanoSystem.Theorems.Recursion

namespace Aim

universe u

open NaturalNumbers

-- Step 2. Operation certificate.

/-- The addition of a system of natural numbers, as a relation. -/
def addRelation (N : Type u) [NaturalNumbers N] : Relation (N × N) N :=
  graph (fun p : N × N => p.1 + p.2)

theorem addRelation_total {N : Type u} [NaturalNumbers N] :
    (addRelation N).Total := by
  exact graph_total (fun p : N × N => p.1 + p.2)

theorem addRelation_singleValued {N : Type u} [NaturalNumbers N] :
    (addRelation N).SingleValued := by
  exact graph_singleValued (fun p : N × N => p.1 + p.2)

-- Step 5. Non-example: a rule with two answers for every pair.

/-- Every pair is related to `0` and to `1`. -/
def twoAnswers (N : Type u) [NaturalNumbers N] : Relation (N × N) N :=
  {q | q.2 = 0 ∨ q.2 = 1}

theorem twoAnswers_total {N : Type u} [NaturalNumbers N] :
    (twoAnswers N).Total := by
  intro p
  refine ⟨0, ?_⟩
  exact Or.inl rfl

theorem twoAnswers_not_singleValued {N : Type u} [NaturalNumbers N] :
    ¬ (twoAnswers N).SingleValued := by
  intro h
  have h01 : (0 : N) = 1 := h (0, 0) 0 1 (Or.inl rfl) (Or.inr rfl)
  exact zero_not_succ (0 : N) h01

-- Step 3. Identification, uniqueness (Landau, Theorem 4, part A).

theorem add_unique {N : Type u} [NaturalNumbers N] (a : N) (g : N → N)
    (h0 : g 0 = a) (hs : ∀ b : N, g (succ b) = succ (g b)) :
    ∀ b : N, g b = a + b := by
  sorry

theorem op_eq_add {N : Type u} [NaturalNumbers N] (f : N → N → N)
    (h0 : ∀ a : N, f a 0 = a) (hs : ∀ a b : N, f a (succ b) = succ (f a b)) :
    ∀ a b : N, f a b = a + b := by
  sorry

-- Step 3. Identification, existence on any Peano system (part B).

theorem exists_add_function {N : Type u} [PeanoSystem N] (a : N) :
    ∃ g : N → N, g PeanoSystem.base = a ∧ ∀ b : N, g (succ b) = succ (g b) := by
  sorry

theorem exists_add_operation {N : Type u} [PeanoSystem N] :
    ∃ f : N → N → N, (∀ a : N, f a PeanoSystem.base = a) ∧
      ∀ a b : N, f a (succ b) = succ (f a b) := by
  sorry

end Aim
```

The web session placed part A in
`Aim/NumberSystems/NaturalNumbers/Theorems/Addition.lean` and part B in a new
`Aim/PeanoSystem/Theorems/Addition.lean`. The names are its names; none was
checked against the naming rule in `Aim/Common/conventions.json`.

### What follows the same pattern

- `*` on the natural numbers: Landau's Theorem 28, with `mul_base` and
  `mul_succ`.
- The order: the contract already carries `le_iff_exists_add` and
  `lt_iff_le_not_le` as the statements that define `≤` and `<`.
- The counting numbers (Landau's own base 1), which are a separate track
  beside the zero-based system.
- Later systems, where step 2 stops being trivial: an operation defined on
  representatives has to be shown independent of the representatives chosen.

## Part 2. Moves

### The concept

An algebra step is one named move. A **fine move** needs one law (rebracket,
reorder, add to both sides, cancel). A **coarse move** is a derived rule:
proved once from fine moves, then used as one step (move a term across,
isolate a variable). A move is stated with the laws it needs, so it applies
only where it is valid. The purpose is the user's: to know which steps are
available in a proof, and to stop repeating the same short derivation.

### The thirteen derived moves against the repository

The move words and statements are from the Claude doc. "Exists as" is the
lemma already in `Aim/` with the same content.

| Move | Statement | Exists as | Needs |
| --- | --- | --- | --- |
| add two equations | `a = b → c = d → a + c = b + d` | not stated | an operation |
| cancel a common term | `a + c = b + c → a = b` | `add_right_cancel` | right cancellation |
| cancel a common factor | `a * c = b * c → c ≠ 0 → a = b` | `mul_right_cancel` | as stated there |
| move a term across | `a + c = b ↔ a = b - c` | `add_eq_iff_eq_sub` | group laws (the lemma also asks for commutativity) |
| subtract two equations | `a = b → c = d → a - c = b - d` | not stated | an operation and negation |
| collect like terms | `a * x + b * x = (a + b) * x` | `add_mul`, read right to left | distributivity |
| isolate a variable | `a * x + b = c → a ≠ 0 → x = (c - b) * a⁻¹` | not stated | field |
| add two inequalities | `a ≤ b → c < d → a + c < b + d` | `add_lt_add_of_le_of_lt` | order and `+` |
| move a term across `≤` | `a + c ≤ b ↔ a ≤ b - c` | not stated | ordered group |
| split an absolute value | `abs a < ε ↔ -ε < a ∧ a < ε` | `abs_lt_iff` | total order, group |
| scale by a positive | `0 < k → a ≤ b → k * a ≤ k * b` | `mul_le_mul_of_nonneg_left` (asks `0 ≤ k`) | ordered ring |
| scale by a negative | `k < 0 → a ≤ b → k * b ≤ k * a` | `mul_le_mul_of_nonpos_left` (asks `k ≤ 0`; statement not compared) | ordered ring |
| isolate a variable under `≤` | `0 < a → (a * x + b ≤ c ↔ x ≤ (c - b) * a⁻¹)` | not stated | ordered field |

The existing lemmas are in
[Operation.lean](../Aim/Algebra/Theorems/Operation.lean),
[AbsoluteValue.lean](../Aim/Algebra/Theorems/AbsoluteValue.lean) and the
files of
[Theorems/OrderedField/](../Aim/Algebra/Theorems/OrderedField/OrderedFieldAggregator.lean).

### Recommended

- **A move is a tag on a lemma, not a second lemma.** The lemma keeps its
  computable name. The move word goes in the docstring and in an attribute
  `@[aim_move]`.
- **No namespace for each structure.** The doc proposed
  `Aim.Group.move_term`. The binder already states the laws a move needs,
  and `AGENTS.md` declares mathematics directly in `namespace Aim`.
- **State the missing ones:** the five marked "not stated".
- **A `moves?` tactic after the tagging.** Register the label attribute
  (`register_label_attr`), try each tagged lemma against the goal or the
  named hypotheses, and report the hits with `TryThis.addSuggestion`.
  Because only tagged lemmas are searched, no lemma of Lean core is
  suggested. It belongs in a tactic file beside
  `Aim/Common/Tactics.lean`; that file is reserved for tactics copied from
  Mathlib. Not compiled.
- **Thin macros only where a move is used constantly.**

### Corrections to the conversations

- `abs_lt` is `abs_lt_iff` here; the Cauchy example would read
  `abs_lt_iff.mp h2`.
- The macro example cites `Aim.eq_sub_iff_add_eq`, which does not exist. The
  project's lemma is `add_eq_iff_eq_sub`.
- "Scale by a positive" and "scale by a negative" were filed at "ordered
  field". Both hold in an ordered ring.

## Part 3. A small reorganization of the algebra

### What exists

- [Laws/Operation.lean](../Aim/Algebra/Laws/Operation.lean) and
  [Laws/Ordered.lean](../Aim/Algebra/Laws/Ordered.lean): each law is a
  `Prop` class that takes the operation as a parameter.
- [Structures/](../Aim/Algebra/Structures/Monoid.lean): the bundles.
- [Theorems/Operation.lean](../Aim/Algebra/Theorems/Operation.lean): each
  lemma lists the individual laws it uses. This is already finer than
  "filed at the weakest structure".

| Rung of the ladder | Bundle in `Aim/Algebra/Structures/` |
| --- | --- |
| magma | none; `[Add X]` alone plays the part |
| semigroup, monoid, commutative monoid | `AddSemigroup`, `AddMonoid`, `AddCommMonoid`; `Semigroup`, `Monoid`, `CommMonoid` |
| cancellative monoid | `AddCancelCommMonoid` |
| group, abelian group | none |
| semiring | `CommSemiring` only |
| ring, commutative ring, integral domain | none |
| field | `Field` |
| ordered monoid, ordered group, ordered ring | none; ALG-001 lists "no bundle joins `+` and `≤`" as gap 1 |
| ordered field, complete ordered field | `OrderedField`, `CompleteOrderedField` |

### Recommended

Two findings of [ERRATA.md](../Aim/Algebra/ERRATA.md) (4 December 2026)
already name both points below: E-02, "Some results are stated above their
natural algebraic level", and E-04, "Intermediate structures remain
incomplete".

- **Add the missing bundles**, each by `extends`, as the existing ones are.
  `AGENTS.md` already asks for group, abelian group, ring, commutative ring
  and integral domain. ALG-001 records that an ordered bundle under
  `OrderedField` can be written as `CommSemiring`, `TotalOrder`,
  `IsAddLEAddRight` and `IsMulPos`.
- **Finish finding E-01 for multiplication.** ALG-001 corrected the short
  names for addition only; `mul_one`, `add_mul` and findings E-02 to E-04 of
  [ERRATA.md](../Aim/Algebra/ERRATA.md) are open.
- **Refile the ordered lemmas by the laws they use, one at a time.** Every
  lemma in `Theorems/OrderedField/` asks for `[OrderedField F]`, and many
  need less, so the natural numbers and the integers cannot use them.
  Weakening a lemma when it is proved avoids rewriting eight files of open
  holes at once.
- **No folder is moved or renamed.** `Laws/`, `Structures/` and `Theorems/`
  stay, and so does the split of `Theorems/OrderedField/` by topic
  (ALG-003).

## Part 4. Proposed in the conversations and not taken

- **Project-owned `Additive`, `Zero`, `One` and a `Signature.lean`.** Lean's
  `Add` is an operation with no laws, which is what a generic addition is.
  An owned class would add a bridge instance and nothing else.
- **One `Magma` with a field `op`, with `+` and `*` as notation over it.**
  This is the question of laws for an arbitrary operation, track A of
  SET-001, which was discussed and not settled.
- **The layout of the Claude doc:** `Aim/Order/`, `Aim/Arithmetic/Nat.lean`,
  one namespace for each structure, `export` into the root, and an
  aggregator `Aim/Arithmetic.lean`. It breaks the aggregator naming rule
  and the flat namespace rule, and one file for the natural numbers removes
  the separation of interface, construction and certificate.
- **"Topology waits."** The decision of 7 December 2026 is the opposite, and
  the code has it: `TopologicalSpace` is a class and `MetricSpace` stores
  its topology.
- **"Diameter waits for completeness."** The order of work has the diameter
  as a relation through `IsLUB` (step 10), which needs no completeness;
  only the diameter as a number waits (step 51).
- **"Existence of least upper bounds stays locked until the Nested Interval
  Property is proved."** The least upper bound property is the axiom of
  `CompleteOrderedField`, through `IsOrderComplete`. Nested intervals give
  it only together with the Archimedean property.
- **"Choose the primitive relation first."** It is chosen: `Preorder` has
  `≤` and `<` joined by `lt_iff_le_not_le`.

Two points on the mathematics of the Claude doc:

- V.5 (`a < b → b ≤ c → a < c`) is listed as needing antisymmetry. With the
  project's definition of `<` it needs only transitivity.
- V.16 (the triangle inequality for `abs`) is listed at "totally ordered
  group". It needs the group to be abelian.

## An order, if this is taken up

Each step stands without the later ones.

1. The certificate for `+` on the natural numbers: the statements of the
   sketch, and the docstring of the contract corrected.
2. The same for `*`.
3. Tag the existing lemmas that are moves; state the five that are missing.
4. The missing bundles, when a number system or a lemma first needs one.
5. Refile the ordered lemmas, each when it is proved.
6. `moves?`.

Steps 1 and 3 add open statements. The user's rule is to prove what is
stated before building the next thing, so the timing is his.

## Open

- Whether the operation certificate is stated in Lean through `graph`, as in
  the sketch, or kept as prose in the notes only.
- Whether a move word is only a docstring and a tag, or also an alias that
  can be typed (`cancel_common`).
- The names and the laws of the ordered bundles under `OrderedField`.
- Whether the project should own `Add`, given that `AGENTS.md` says the
  project owns its definitions. This note recommends against; it is his to
  decide.
- Which backlog item owns this: ALG-001 (the algebra hooked up to the
  number systems), NAT-001 (Theorems 4 and 28), or a new one.
- How the outline of the Claude doc, Parts I to VI, relates to the notes
  planned in NOTES-001.
