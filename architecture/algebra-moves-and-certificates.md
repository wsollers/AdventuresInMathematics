# Algebra: Moves, Operation Certificates and a Small Reorganization

Recorded on 8 December 2026 at the user's request, so that the idea is not
lost: "we will modify it considerably before implementing but I want it
recorded in case i get side tracked". This file is a snapshot of a
discussion. It does not authorize any Lean file, and it has no backlog item
of its own.

**One part has been implemented.** On 8 December 2026 the user said of the
sketches of Part 1b "i meant implement them", and that part is now under
`Aim/`; see "Implemented" in Part 1b. It is tracked under SET-001, track A.
Nothing else in this note has been written under `Aim/`.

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
left as `sorry`. The two sketches in Part 1b (addition, then
multiplication) compiled the same way with every proof written. The eighteen statements of table A in Part 2b compiled
the same way, each with `sorry`. Nothing else in Parts 2 and 3 was compiled.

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
| 2. Operation certificate | Not stated for `+` at `f3de944`. Since 8 December 2026 it is proved once for every binary operation: `BinaryOperation.toRelation_total` and `BinaryOperation.toRelation_singleValued` in [Theorems/LawOfComposition.lean](../Aim/Algebra/Operations/Theorems/LawOfComposition.lean), citing `graph_total` and `graph_singleValued`. On a type, "closed" is the type of the function. |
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
import Aim.Relations.Functions.Theorems.Graph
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

## Part 1b. Generic addition and multiplication, and their identities

Recorded on 8 December 2026 at the user's request ("Yes, record it"). His
two questions, in his words:

- "But first let us approach Arithmetic. The generic Addition, and property.
  How do we define that"
- "How do we generically define additive identity"
- "Do multiplication too"

The sketch below is Claude's answer. The user has not confirmed it, and
nothing under `Aim/` was written for it.

**The code is kept in the working tree**, at the user's request on
8 December 2026 ("Lets get them into the working tree"):

- [sketches/Operations.lean](sketches/Operations.lean): the operation, its
  laws, addition and multiplication, the joining theorems and the
  non-example. It is the code of the two sketches below in one file.
- [sketches/RewriteSpelling.lean](sketches/RewriteSpelling.lean): the tests
  of `0` against `Zero.zero` and of a general law under `rw`, with the
  failures written as `fail_if_success`.

Both are outside `Aim/`, in the namespace `AimSketch`, and nothing imports
them. Each compiles with `lake env lean architecture/sketches/<file>`, with
every proof written. The user kept them: "We can save the sketches there".

### Implemented (8 December 2026)

The user's instruction: "We can save the sketches there, but i meant
implement them". Written under `Aim/`, with every proof:

| File | Holds |
| --- | --- |
| [Laws/Operation.lean](../Aim/Algebra/Laws/Operation.lean) | `BinaryOperation`; the general laws `Associative`, `Commutative`, `IsLeftIdentity`, `IsRightIdentity`, `IsIdentity`, `HasIdentity`, `IsLeftAbsorbing`, `IsRightAbsorbing`, `IsAbsorbing`, `LeftDistributiveOver`, `RightDistributiveOver`, `DistributiveOver`; `addition` and `multiplication`. The classes are unchanged. |
| [Theorems/BinaryOperation.lean](../Aim/Algebra/Theorems/BinaryOperation.lean) | the theorems proved once, and one `_iff` theorem for each of twelve classes. Since 26 December 2026 the definitions and theorems about identity and absorbing elements are in [Aim/Algebra/Elements](../Aim/Algebra/Elements/ElementsAggregator.lean) |
| [Interface/LawOfComposition.lean](../Aim/Algebra/Operations/Interface/LawOfComposition.lean) | `BinaryOperation.toRelation` (moved here on 26 December 2026) |
| [Theorems/LawOfComposition.lean](../Aim/Algebra/Operations/Theorems/LawOfComposition.lean) | the operation certificate: `toRelation_total`, `toRelation_singleValued` |
| [tests/Operations.lean](../tests/Operations.lean) | a bundle gives the general laws; the certificate for `addition`; the non-example `second` |

The placement is the one recorded in
[relations-functions-maps.md](relations-functions-maps.md), "Files and
namespaces": the whole-type laws in the laws file, which imports nothing
from the project, and the view through a graph in `Aim/Relations/Functions`.

Names changed from the sketch, to follow the naming rule (a theorem whose
main hypothesis is `P …` is in the namespace `P`; a property comes first in
a name):

| In the sketch | Under `Aim/` |
| --- | --- |
| `left_identity_eq_right_identity op e f he hf` | `he.eq_of_isRightIdentity hf` (`IsLeftIdentity.eq_of_isRightIdentity`) |
| `identity_unique op e f he hf` | `he.unique hf` (`IsIdentity.unique`) |
| `isIdentity_of_commutative op hc e he` | `he.isIdentity_of_commutative hc` |
| `left_absorbing_eq_right_absorbing`, `absorbing_unique` | `IsLeftAbsorbing.eq_of_isRightAbsorbing`, `IsAbsorbing.unique` |
| `distributiveOver_of_commutative mul add hc hl` | `hl.distributiveOver_of_commutative hc` |
| `addition_isIdentity_zero_iff`, `multiplication_isIdentity_one_iff` | `isIdentity_zero_iff`, `isIdentity_one_iff` |

Added beyond the sketch: `isAbsorbing_zero_iff`.

Evidence: `lake build Aim.Algebra.AlgebraAggregator
Aim.Relations.Functions.FunctionsAggregator` succeeds; `tests/Operations.lean` and
`tests/Algebra.lean` compile; `python scripts/check_conventions.py` passes;
`#print axioms` shows no `sorryAx` under the new theorems. The full
`lake build` stops at `Aim/MetricSpaces/Spaces/MetricSpaces.lean`, in a
proof the user is writing; that file was not touched.

Not done: no number system has a file stating the general laws of its own
`+` and `*` by name, and the identification step (Theorems 4 and 28) is
not stated.

### How it is defined today

| Layer | What it is | Where |
| --- | --- | --- |
| The operation | `[Add X]`, Lean's own class: one function `X → X → X`, no laws | Lean core |
| The named element | `[Zero X]`, Lean's own class: one element, no laws | Lean core |
| A property | a `Prop` class on the type, with the operation as a parameter: `IsAddAssoc X`, `IsAddComm X`, `IsZeroAdd X`, `IsAddZero X`, `IsAddNegCancel X`, `IsAddLeftCancel X`, `IsAddRightCancel X` | [Laws/Operation.lean](../Aim/Algebra/Laws/Operation.lean) |
| A noun | a bundle by `extends`: `AddSemigroup`, `AddMonoid`, `AddCommMonoid`, `AddCancelCommMonoid` | [Structures/Monoid.lean](../Aim/Algebra/Structures/Monoid.lean) |

`Monoid.lean` says of the first row: "A magma is a type with one operation
and no laws. It needs no class here: `Add X` and `Mul X` are already that."

What that leaves undefined:

- The words "binary operation", "addition" and "identity" have no
  definition in the project that the notes can cite.
- A property exists only at the notation: `IsAddAssoc X` and, separately,
  `IsMulAssoc X`, and no "an operation is associative".
- Nothing states that `+` is an operation (step 2 of the template in
  Part 1).
- The inverse law is a class on one side only: `a + -a = 0`.

### The definitions are already designed

[relations-functions-maps.md](relations-functions-maps.md), section
"Operations", has `BinaryOperation X` and the table of laws of one
operation, with the names `op.Associative`, `op.Commutative`,
`op.IsLeftIdentity e`, `op.IsRightIdentity e`, `op.IsIdentity e` and
`op.HasIdentity`. It was discussed with the user on 3 December 2026, none of
it is written, and it is track A of SET-001, which is not settled. The
sketch uses those names. What the sketch adds to that design:

- `addition X`, the operation written `+`, so that "addition is
  associative" is `(addition X).Associative`.
- A joining theorem for each class: the class says the general property of
  the addition.
- The operation certificate, proved once for every binary operation.
- Uniqueness of the identity, which is what allows "the" identity.
- A non-example for the identity.

### Sketch (compiled, no statement open)

Two scratch files, compiled against the project with `lake env lean`
(Lean 4.32.1), exit 0, no `sorry`. They are joined here and the repeated
declarations are written once.

```lean
/-- A binary operation on `X`: a function that takes two elements of `X`
and gives an element of `X`. -/
abbrev BinaryOperation (X : Type u) : Type u := X → X → X

namespace BinaryOperation

/-- The operation is associative. -/
def Associative {X : Type u} (op : BinaryOperation X) : Prop :=
  ∀ a b c : X, op (op a b) c = op a (op b c)

/-- The operation is commutative. -/
def Commutative {X : Type u} (op : BinaryOperation X) : Prop :=
  ∀ a b : X, op a b = op b a

/-- `e` is a left identity of the operation: `op e a = a` for every `a`. -/
def IsLeftIdentity {X : Type u} (op : BinaryOperation X) (e : X) : Prop :=
  ∀ a : X, op e a = a

/-- `e` is a right identity of the operation: `op a e = a` for every `a`. -/
def IsRightIdentity {X : Type u} (op : BinaryOperation X) (e : X) : Prop :=
  ∀ a : X, op a e = a

/-- `e` is an identity of the operation: a left identity and a right
identity. -/
def IsIdentity {X : Type u} (op : BinaryOperation X) (e : X) : Prop :=
  op.IsLeftIdentity e ∧ op.IsRightIdentity e

/-- The operation has an identity. -/
def HasIdentity {X : Type u} (op : BinaryOperation X) : Prop :=
  ∃ e : X, op.IsIdentity e

/-- The operation as a relation from pairs to elements. -/
def toRelation {X : Type u} (op : BinaryOperation X) : Relation (X × X) X :=
  graph (fun p : X × X => op p.1 p.2)

/-- Every binary operation is total. -/
theorem toRelation_total {X : Type u} (op : BinaryOperation X) :
    op.toRelation.Total := by
  exact graph_total (fun p : X × X => op p.1 p.2)

/-- Every binary operation is single-valued. -/
theorem toRelation_singleValued {X : Type u} (op : BinaryOperation X) :
    op.toRelation.SingleValued := by
  exact graph_singleValued (fun p : X × X => op p.1 p.2)

/-- A left identity and a right identity are equal. -/
theorem left_identity_eq_right_identity {X : Type u} (op : BinaryOperation X)
    (e f : X) (he : op.IsLeftIdentity e) (hf : op.IsRightIdentity f) :
    e = f := by
  have h1 : op e f = f := he f
  have h2 : op e f = e := hf e
  rw [h2] at h1
  exact h1

/-- An operation has at most one identity. -/
theorem identity_unique {X : Type u} (op : BinaryOperation X)
    (e f : X) (he : op.IsIdentity e) (hf : op.IsIdentity f) : e = f := by
  exact left_identity_eq_right_identity op e f he.1 hf.2

/-- For a commutative operation a left identity is an identity. -/
theorem isIdentity_of_commutative {X : Type u} (op : BinaryOperation X)
    (hc : op.Commutative) (e : X) (he : op.IsLeftIdentity e) :
    op.IsIdentity e := by
  constructor
  . exact he
  . intro a
    rw [hc a e]
    exact he a

end BinaryOperation

/-- The addition of `X`: the binary operation written `+`. -/
def addition (X : Type u) [Add X] : BinaryOperation X :=
  fun a b => a + b

/-- The class for `+` says the general property of the addition. -/
theorem isAddAssoc_iff {X : Type u} [Add X] :
    IsAddAssoc X ↔ (addition X).Associative := by
  constructor
  . intro h
    exact h.add_assoc
  . intro h
    exact ⟨h⟩

/-- The class `IsZeroAdd` says that `0` is a left identity of addition. -/
theorem isZeroAdd_iff {X : Type u} [Add X] [Zero X] :
    IsZeroAdd X ↔ (addition X).IsLeftIdentity 0 := by
  constructor
  . intro h
    exact h.zero_add
  . intro h
    exact ⟨h⟩

/-- `0` is the identity of addition exactly when both zero laws hold. -/
theorem addition_isIdentity_zero_iff {X : Type u} [Add X] [Zero X] :
    (addition X).IsIdentity 0 ↔ IsZeroAdd X ∧ IsAddZero X := by
  constructor
  . intro h
    exact ⟨⟨h.1⟩, ⟨h.2⟩⟩
  . intro h
    exact ⟨h.1.zero_add, h.2.add_zero⟩

/-- Any identity of addition is `0`. -/
theorem eq_zero_of_isIdentity {X : Type u} [Add X] [Zero X]
    [IsZeroAdd X] [IsAddZero X] (e : X) (he : (addition X).IsIdentity e) :
    e = 0 := by
  have h0 : (addition X).IsIdentity 0 :=
    addition_isIdentity_zero_iff.mpr ⟨inferInstance, inferInstance⟩
  exact BinaryOperation.identity_unique (addition X) e 0 he h0

/-- Non-example: "take the second". Every element is a left identity and
there is no identity. -/
def second : BinaryOperation Bool := fun _ b => b

theorem second_isLeftIdentity (e : Bool) : second.IsLeftIdentity e := by
  intro a
  rfl

theorem second_not_hasIdentity : ¬ second.HasIdentity := by
  intro h
  obtain ⟨e, he⟩ := h
  have ht : second true e = true := he.2 true
  have hf : second false e = false := he.2 false
  have h1 : e = true := ht
  have h2 : e = false := hf
  rw [h1] at h2
  exact Bool.noConfusion h2
```

Also compiled and of the same shape: `isAddComm_iff` and `isAddZero_iff`.
Choosing an operation as the addition is `instance : Add X := ⟨op⟩`, which
compiled as an `example`.

### What the sketch says

- **Addition.** An addition on `X` is a binary operation on `X` that is
  written `+`. `Add X` supplies it; `addition X` names it.
- **Identity.** An identity is a property of an element: `e` is an identity
  of `op` when `op e a = a` and `op a e = a` for every `a`. "Has an
  identity" is the property of the operation.
- **The additive identity.** `Zero X` gives a named element with no law.
  `IsZeroAdd X` and `IsAddZero X` say that this element is the left and the
  right identity of `+`. `eq_zero_of_isIdentity` is the proof that no other
  element is one. This is step 3 of the template in Part 1, existence and
  uniqueness.
- **Both sides are needed.** `second` has every element as a left identity
  and has no identity. For a commutative operation one side is enough, which
  is the existing `add_zero_of_add_comm` said once for any operation.
- **The certificate.** Step 2 of the template holds for every binary
  operation on a type, by `graph_total` and `graph_singleValued`. It has
  content again only where an operation is defined on representatives.
- **The multiplicative identity** needs no new definition: `IsOneMul` and
  `IsMulOne` say the same property of `*` and `1`.
- **The pattern** is the one the user chose for topology on
  7 December 2026: `IsTopology` is the textbook predicate and
  `TopologicalSpace` is the class.

### Multiplication (compiled, no statement open)

Asked for by the user after the addition sketch: "Do multiplication too".
One scratch file, compiled the same way, exit 0, no `sorry`. It repeats the
declarations of the addition sketch and adds the ones below.

Multiplication has what addition has, said of `*` and `1`, and two things
addition does not have: an absorbing element, `0`, and a law that joins it
to addition, distributivity. The names `IsLeftAbsorbing`, `IsAbsorbing`,
`LeftDistributiveOver` and `DistributiveOver` are those of the 29 November
design.

```lean
namespace BinaryOperation

/-- `z` is a left absorbing element of the operation: `op z a = z` for
every `a`. -/
def IsLeftAbsorbing {X : Type u} (op : BinaryOperation X) (z : X) : Prop :=
  ∀ a : X, op z a = z

/-- `z` is a right absorbing element of the operation: `op a z = z` for
every `a`. -/
def IsRightAbsorbing {X : Type u} (op : BinaryOperation X) (z : X) : Prop :=
  ∀ a : X, op a z = z

/-- `z` is an absorbing element of the operation. -/
def IsAbsorbing {X : Type u} (op : BinaryOperation X) (z : X) : Prop :=
  op.IsLeftAbsorbing z ∧ op.IsRightAbsorbing z

/-- A left absorbing element and a right absorbing element are equal. -/
theorem left_absorbing_eq_right_absorbing {X : Type u}
    (op : BinaryOperation X) (z w : X)
    (hz : op.IsLeftAbsorbing z) (hw : op.IsRightAbsorbing w) : z = w := by
  have h1 : op z w = z := hz w
  have h2 : op z w = w := hw z
  rw [h1] at h2
  exact h2

/-- An operation has at most one absorbing element. -/
theorem absorbing_unique {X : Type u} (op : BinaryOperation X)
    (z w : X) (hz : op.IsAbsorbing z) (hw : op.IsAbsorbing w) : z = w := by
  exact left_absorbing_eq_right_absorbing op z w hz.1 hw.2

/-- `mul` distributes over `add` from the left:
`mul a (add b c) = add (mul a b) (mul a c)`. -/
def LeftDistributiveOver {X : Type u} (mul add : BinaryOperation X) : Prop :=
  ∀ a b c : X, mul a (add b c) = add (mul a b) (mul a c)

/-- `mul` distributes over `add` from the right:
`mul (add a b) c = add (mul a c) (mul b c)`. -/
def RightDistributiveOver {X : Type u} (mul add : BinaryOperation X) : Prop :=
  ∀ a b c : X, mul (add a b) c = add (mul a c) (mul b c)

/-- `mul` distributes over `add`. -/
def DistributiveOver {X : Type u} (mul add : BinaryOperation X) : Prop :=
  mul.LeftDistributiveOver add ∧ mul.RightDistributiveOver add

/-- For a commutative `mul`, distributing from the left gives distributing
from the right. -/
theorem distributiveOver_of_commutative {X : Type u}
    (mul add : BinaryOperation X) (hc : mul.Commutative)
    (hl : mul.LeftDistributiveOver add) : mul.DistributiveOver add := by
  constructor
  . exact hl
  . intro a b c
    rw [hc (add a b) c, hc a c, hc b c]
    exact hl c a b

end BinaryOperation

/-- The multiplication of `X`: the binary operation written `*`. -/
def multiplication (X : Type u) [Mul X] : BinaryOperation X :=
  fun a b => a * b

theorem isMulAssoc_iff {X : Type u} [Mul X] :
    IsMulAssoc X ↔ (multiplication X).Associative := by
  constructor
  . intro h
    exact h.mul_assoc
  . intro h
    exact ⟨h⟩

theorem isMulComm_iff {X : Type u} [Mul X] :
    IsMulComm X ↔ (multiplication X).Commutative := by
  constructor
  . intro h
    exact h.mul_comm
  . intro h
    exact ⟨h⟩

/-- The class `IsOneMul` says that `1` is a left identity of
multiplication. -/
theorem isOneMul_iff {X : Type u} [Mul X] [One X] :
    IsOneMul X ↔ (multiplication X).IsLeftIdentity 1 := by
  constructor
  . intro h
    exact h.one_mul
  . intro h
    exact ⟨h⟩

/-- The class `IsMulOne` says that `1` is a right identity of
multiplication. -/
theorem isMulOne_iff {X : Type u} [Mul X] [One X] :
    IsMulOne X ↔ (multiplication X).IsRightIdentity 1 := by
  constructor
  . intro h
    exact h.mul_one
  . intro h
    exact ⟨h⟩

/-- `1` is the identity of multiplication exactly when both one laws
hold. -/
theorem multiplication_isIdentity_one_iff {X : Type u} [Mul X] [One X] :
    (multiplication X).IsIdentity 1 ↔ IsOneMul X ∧ IsMulOne X := by
  constructor
  . intro h
    exact ⟨⟨h.1⟩, ⟨h.2⟩⟩
  . intro h
    exact ⟨h.1.one_mul, h.2.mul_one⟩

/-- Any identity of multiplication is `1`. -/
theorem eq_one_of_isIdentity {X : Type u} [Mul X] [One X]
    [IsOneMul X] [IsMulOne X] (e : X)
    (he : (multiplication X).IsIdentity e) : e = 1 := by
  have h1 : (multiplication X).IsIdentity 1 :=
    multiplication_isIdentity_one_iff.mpr ⟨inferInstance, inferInstance⟩
  exact BinaryOperation.identity_unique (multiplication X) e 1 he h1

/-- The class `IsZeroMul` says that `0` is a left absorbing element of
multiplication. -/
theorem isZeroMul_iff {X : Type u} [Mul X] [Zero X] :
    IsZeroMul X ↔ (multiplication X).IsLeftAbsorbing 0 := by
  constructor
  . intro h
    exact h.zero_mul
  . intro h
    exact ⟨h⟩

/-- The class `IsMulZero` says that `0` is a right absorbing element of
multiplication. -/
theorem isMulZero_iff {X : Type u} [Mul X] [Zero X] :
    IsMulZero X ↔ (multiplication X).IsRightAbsorbing 0 := by
  constructor
  . intro h
    exact h.mul_zero
  . intro h
    exact ⟨h⟩

/-- Any absorbing element of multiplication is `0`. -/
theorem eq_zero_of_isAbsorbing {X : Type u} [Mul X] [Zero X]
    [IsZeroMul X] [IsMulZero X] (z : X)
    (hz : (multiplication X).IsAbsorbing z) : z = 0 := by
  have h0 : (multiplication X).IsAbsorbing 0 :=
    ⟨IsZeroMul.zero_mul, IsMulZero.mul_zero⟩
  exact BinaryOperation.absorbing_unique (multiplication X) z 0 hz h0

/-- The class `IsMulAdd` says that multiplication distributes over addition
from the left. -/
theorem isMulAdd_iff {X : Type u} [Add X] [Mul X] :
    IsMulAdd X ↔
      (multiplication X).LeftDistributiveOver (addition X) := by
  constructor
  . intro h
    exact h.mul_add
  . intro h
    exact ⟨h⟩

/-- The class `IsAddMul` says that multiplication distributes over addition
from the right. -/
theorem isAddMul_iff {X : Type u} [Add X] [Mul X] :
    IsAddMul X ↔
      (multiplication X).RightDistributiveOver (addition X) := by
  constructor
  . intro h
    exact h.add_mul
  . intro h
    exact ⟨h⟩

/-- If `0` and `1` are different, the identity of multiplication is not its
absorbing element. -/
theorem not_isAbsorbing_one {X : Type u} [Mul X] [Zero X] [One X]
    [IsZeroMul X] [IsMulZero X] [IsZeroNeOne X] :
    ¬ (multiplication X).IsAbsorbing 1 := by
  intro h
  have h1 : (1 : X) = 0 := eq_zero_of_isAbsorbing 1 h
  exact IsZeroNeOne.zero_ne_one h1.symm
```

| Class in `Aim/` | The general property it says |
| --- | --- |
| `IsMulAssoc X` | `(multiplication X).Associative` |
| `IsMulComm X` | `(multiplication X).Commutative` |
| `IsOneMul X` | `(multiplication X).IsLeftIdentity 1` |
| `IsMulOne X` | `(multiplication X).IsRightIdentity 1` |
| `IsZeroMul X` | `(multiplication X).IsLeftAbsorbing 0` |
| `IsMulZero X` | `(multiplication X).IsRightAbsorbing 0` |
| `IsMulAdd X` | `(multiplication X).LeftDistributiveOver (addition X)` |
| `IsAddMul X` | `(multiplication X).RightDistributiveOver (addition X)` |

What this part says:

- **The multiplicative identity** is the identity of the multiplication.
  No new definition was needed: `IsIdentity` and `identity_unique` are the
  ones used for `0` and `+`.
- **Zero has two roles.** It is the identity of addition and the absorbing
  element of multiplication. Both are unique, by proofs of the same shape.
- **`1` is not `0`** is the statement that the identity of multiplication
  is not its absorbing element (`not_isAbsorbing_one`, from `IsZeroNeOne`).
- **Distributivity is a law of two operations.** It is the only law here
  that mentions both, and it is why multiplication cannot be certified
  apart from addition. For a commutative multiplication one side gives the
  other (`distributiveOver_of_commutative`).
- **For the natural numbers** the identification step is Landau's
  Theorem 28 with `mul_base` and `mul_succ`, as Part 1 says for Theorem 4.

Lean core has classes of the same kind, over an arbitrary operation:
`Std.Associative`, `Std.Commutative`, `Std.LawfulLeftIdentity` and
`Std.LawfulIdentity` (checked with `#check` in the scratch file).
[Laws/Operation.lean](../Aim/Algebra/Laws/Operation.lean) already bridges the
first two so that `ac_rfl` works. The project's own definitions are the ones
the notes would cite.

### Limits

- The classes stay. The 3 December discussion found that a general law at
  `+` reads `(fun a b => a + b) a 0 = a`; `exact` accepts it for
  `a + 0 = a` and `rw` does not find it in the goal. The joining theorems
  are for the notes and for honesty, and the proofs keep citing `add_zero`.
- The names of the theorems were not checked against the naming rule in
  `Aim/Common/conventions.json`. The names of the definitions are those of
  the 29 November design.
- The user asked whether the laws can be written with the words, "Like
  a * one = a and a + zero = a instead of the numbers". `Zero` and `One`
  are Lean core's classes, and `0` and `1` are notation for `Zero.zero` and
  `One.one` (core's `Zero.toOfNat0` and `One.toOfNat1`). Tested in a scratch
  file: `(0 : X) = Zero.zero` holds by `rfl`; after `open Zero One` the
  statement `a + zero = a` compiles and `exact` closes it with the existing
  `add_zero`; `rw` fails in both directions, a law in one spelling against
  a goal in the other. So one spelling has to be used throughout, and every
  class and proof in `Aim/` uses `0` and `1` today. The general definitions
  have neither: the identity there is the variable `e`. The user's
  decision, 8 December 2026: "leave it be". The trouble and the ways
  through are Q31 of
  [the working notes](../Aim/Topology/Topology/NOTES.md), and the tests are
  [sketches/RewriteSpelling.lean](sketches/RewriteSpelling.lean).
- The inverse and cancellation are in the 29 November table and were not
  sketched here. For multiplication both carry the side condition `a ≠ 0`
  (`IsMulInvCancel`), and there is no class for cancelling a factor.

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
| cancel a common factor | `a * c = b * c → c ≠ 0 → a = b` | `mul_right_cancel₀` | as stated there |
| move a term across | `a + c = b ↔ a = b - c` | `add_eq_iff_eq_sub` | group laws (the lemma also asks for commutativity) |
| subtract two equations | `a = b → c = d → a - c = b - d` | not stated | an operation and negation |
| collect like terms | `a * x + b * x = (a + b) * x` | `add_mul`, read right to left | distributivity |
| isolate a variable | `a * x + b = c → a ≠ 0 → x = (c - b) * a⁻¹` | not stated | field |
| add two inequalities | `a ≤ b → c < d → a + c < b + d` | `add_lt_add_of_le_of_lt` | order and `+` |
| move a term across `≤` | `a + c ≤ b ↔ a ≤ b - c` | not stated | ordered group |
| split an absolute value | `abs a < ε ↔ -ε < a ∧ a < ε` | `abs_lt` | total order, group |
| scale by a positive | `0 < k → a ≤ b → k * a ≤ k * b` | `mul_le_mul_of_nonneg_left` (asks `0 ≤ k`) | ordered ring |
| scale by a negative | `k < 0 → a ≤ b → k * b ≤ k * a` | `mul_le_mul_of_nonpos_left` (asks `k ≤ 0`; statement not compared) | ordered ring |
| isolate a variable under `≤` | `0 < a → (a * x + b ≤ c ↔ x ≤ (c - b) * a⁻¹)` | not stated | ordered field |

The existing lemmas are in
[Operation.lean](../Aim/Algebra/Theorems/Operation.lean),
[AbsoluteValue.lean](../Aim/Algebra/Theorems/OrderedField/AbsoluteValue/AbsoluteValue.lean) and the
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

- `abs_lt` was `abs_lt_iff` here until 15 December 2026, when the
  arithmetic names were changed to Mathlib's. The Cauchy example reads
  `abs_lt.mp h2`.
- The macro example cites `Aim.eq_sub_iff_add_eq`, which does not exist. The
  project's lemma is `add_eq_iff_eq_sub`.
- "Scale by a positive" and "scale by a negative" were filed at "ordered
  field". Both hold in an ordered ring.

## Part 2b. Candidate moves from evidence

Added later on 8 December 2026. The user's words: "There is no need for a
move over a single step except fluency. I do want fluency, but I am not sure
it developed a set of the correct moves." He asked for a set of candidates.
The list of Part 2 came from memory; this one comes from two sweeps.

### The three tests

1. **More than one fine step.** His rule.
2. **Seen in use:** in his own written proofs, or in the book proofs on the
   path of the order of work.
3. **Statable:** the laws it needs exist in `Aim/`.

### The two sweeps and their limits

- **His proofs.** A subagent read the written proofs under `Aim/Algebra`,
  `Aim/NumberSystems`, `Aim/OrderTheory`, `Aim/MetricSpaces` and
  `Aim/Topology` for runs of two or more tactic steps that carry out one
  manipulation. Files with written proofs were read completely; files that
  are mostly `sorry` were sampled by script, so a short proof there could be
  missed. It found 21 distinct runs. Five of its cited locations were
  checked against the files and matched.
- **The books.** A subagent read the proofs of about 60 results through the
  Librarian: Sutherland, *Introduction to Metric and Topological Spaces*,
  chapters 4 to 6; Kaplansky, *Set Theory and Metric Spaces*, Theorems 26
  to 47; Abbott, *Understanding Analysis*, sections 1.2, 1.3, 2.2, 2.3 and
  2.6; Ó Searcóid, *Metric Spaces*, chapters 2, 5, 6 and 7. It found 30
  distinct manipulations. Two of its citations were read and matched
  (Sutherland, Proposition 5.31, p. 53; Abbott, Theorem 2.3.3(ii), p. 51).
  Ash was not found in the library. Ross, Bartle and Spivak are in the
  library and were not read.
- **Counts** are written occurrences as the sweeps reported them. One line
  of a book proof can count under two moves.
- **Mathlib names** were checked only as far as this: the name occurs in the
  Mathlib source of the validation package. The statements were not
  compared.

### A. Seen, more than one step, and not stated in `Aim/`

All eighteen statements of rows 1 to 14 compiled as statements, with `sorry`, in one
scratch file against the project. "Own" is the count in his proofs, "books"
the count in the book proofs.

| # | Move in words | Statement | Fine steps it replaces | Seen | Name (Mathlib's where it has one) |
| --- | --- | --- | --- | --- | --- |
| 1 | Cancel an adjacent inverse pair | `a + b + -b = a`; `a + -b + b = a`; `a * b * b⁻¹ = a` for `b ≠ 0` | rebracket, inverse law, identity law | own 8 on its own, and at the end of every "move a term" and "cancel a common term" run; 4 for `*` | `add_neg_cancel_right`, `neg_add_cancel_right`, `mul_inv_cancel_right₀` |
| 2 | Rearrange three terms | `a + b + c = a + c + b`; `a + (b + c) = b + (a + c)` | rebracket, reorder the inner pair, rebracket back | own 7; books 3 (regrouping a difference of sums) | `add_right_comm`, `add_left_comm` |
| 3 | Rule out the impossible case by totality | `¬ a ≤ b → b ≤ a` | totality, case split, contradiction | own 7 | `le_of_not_ge` |
| 4 | Two bounds add to a whole | `a < ε / 2 → b < ε / 2 → a + b < ε` | add two strict inequalities, `ε / 2 + ε / 2 = ε` | books 13 | none found; `add_lt_of_lt_half_of_lt_half` by the naming rule |
| 5 | Triangle through a middle element, then bound each leg | `dist x y < p → dist y z ≤ q → dist x z < p + q` | triangle inequality, add the two bounds, mixed chain | books 12 | none found; `dist_lt_add_of_lt_of_le` by the naming rule |
| 6 | Insert and subtract a term, then the triangle inequality | `abs (a - c) ≤ abs (a - b) + abs (b - c)` | `a - c = (a - b) + (b - c)`, triangle inequality for `abs` | books 4 | `abs_sub_le` |
| 7 | Size from closeness | `abs (x - l) < c → abs x < abs l + c` | `x = (x - l) + l`, triangle inequality, add the bound | books 4 | none found |
| 8 | Reverse triangle inequality for a distance | `abs (dist a c - dist b c) ≤ dist a b` | triangle inequality, move a term across, both ways | books 4 | `abs_dist_sub_le` |
| 9 | The triangle inequality twice | `dist a d ≤ dist a b + dist b c + dist c d` | triangle inequality, again on one leg, add to both sides | books 3 | `dist_triangle4` |
| 10 | Subtracting a positive element gives strictly less | `0 < e → a - e < a` | move a term across, a positive summand makes the sum larger | books 3; own 1 (`x - 1 < x`, question Q23 of the topology notes) | `sub_lt_self` |
| 11 | A summand is at most the sum | `0 ≤ b → a ≤ a + b` | add `a` to both sides, identity law | books 3 | `le_add_of_nonneg_right` |
| 12 | Move a term across `≤` | `a ≤ c - b ↔ a + b ≤ c`; `a - c ≤ b ↔ a ≤ b + c` | add to both sides, rebracket, cancel | books 8 | `le_sub_iff_add_le`, `sub_le_iff_le_add`; the strict forms are stated already |
| 13 | From `a = a + k`, `k = 0` | `a = a + k ↔ k = 0` | write `a` as `a + 0`, cancel on the left | own 2, one of them by hand in 8 steps | `left_eq_add` in Mathlib; `left_eq_add_iff` by the naming rule |
| 14 | Approximate a least upper bound within a margin | `IsLUB S u → 0 < ε → ∃ s, s ∈ S ∧ u - ε < s` | row 10, then `exists_mem_gt_of_lt_isLUB` | books 5 | `IsLUB.exists_between_sub_self` in Mathlib, a different statement shape |
| 15 | Zero sits between an element and its negation | `0 ≤ a → -a ≤ a`; `0 < a → -a < a` | the negation of a nonnegative element is nonpositive, chain through `0` | own 2 on 8 December 2026 (`abs_of_nonneg`, `abs_nonneg`); named by the user as a move: "zero between -a a" | `neg_le_self`, added to `Negation.lean` on 8 December 2026 with its proof; `neg_lt_self`, stated there with a hole |

One more is a route and not a lemma. The strict form of a `≤` lemma took
15 steps in `add_lt_add_left`, and nine open strict lemmas in
[Addition.lean](../Aim/Algebra/Theorems/OrderedField/Addition/Addition.lean) need
the same. With `lt_of_le_of_ne`, which is proved in
[PartialOrder.lean](../Aim/OrderTheory/Orders/PartialOrder.lean), each is three
steps: the `≤` lemma, `≠` by cancellation, then `lt_of_le_of_ne`.

### B. Seen, and the one lemma already exists

Fluency here comes from proving the lemma and citing it, not from a new
move.

| Move in words | Lemma in `Aim/` | State | Seen |
| --- | --- | --- | --- |
| Move a term across an equation | `add_eq_iff_eq_sub`, `add_eq_iff_eq_sub_left` | proved | own 13 |
| Cancel a common term | `add_right_cancel`, `add_left_cancel`, `le_of_add_le_add_right` | proved | own 5 |
| Multiply by an inverse and cancel | `mul_eq_iff_eq_div`, `mul_left_cancel₀` | proved | own 8 |
| Take `a < b` apart | `le_of_lt`, `not_le_of_gt` | proved; later proofs unfold `<` again without citing them | own 6 |
| Build `a < b` from its two halves | `lt_of_le_not_ge` | hole | own 8 |
| Split on the larger element, for `max` and `min` | `max_eq_left`, `max_eq_right` | proved; the run itself is a case split | own 10 |
| Two one-sided bounds and one bound on `abs` | `abs_sub_lt_iff`, `abs_lt` | holes | books 7 |
| The least of two radii | `lt_min_iff`, `lt_min` | holes | books 7 |
| The larger of two indices | `max_le_iff`; `le_max_left`, `le_max_right` | hole; proved | books 5 |
| Scale a strict bound by a positive constant | `lt_div_iff₀`, `div_lt_iff₀` | holes | books 9 |
| Swap the two elements | `abs_sub_comm`; `dist_comm` is a field of `MetricSpace` | hole | books 7 |
| The gap of a strict inequality is positive | `sub_pos` | hole | books 4 |
| Replace a factor by its bound | `mul_le_mul_of_nonneg_right` | hole | books 3 |
| Pull a constant out of `abs` | `abs_mul` | hole | books 3 |
| True for every positive margin, so `≤` | `le_of_forall_pos_le_add` | hole | books 1 |
| Add two inequalities | `add_le_add`; `add_lt_add` and the two mixed forms | proved; holes | own 1, and inside rows 4 and 5 of table A |

### C. Seen, and not statable yet

| Move in words | Seen | Waits for |
| --- | --- | --- |
| Bound every element, then pass to the supremum or infimum | books 9 | a supremum operation (step 51 of the order of work) |
| Archimedean choice with the reciprocal flipped (`1 / n < ε`) | books 5 | the `natCast` lemmas (step 50) |
| Half of a positive distance as the margin | books 5 | `dist_pos`, which is not stated; `half_pos` is |
| A finite maximum as a bound for every term | books 4 | a finite maximum |
| Product difference, lower bound from closeness, common denominator | books 3 each | nothing; they belong to the limit theorems (step 49 and after) |

### Not moves

- **Unfolding `-` and `/` and folding back** (about 20 rewrites in 17 of his
  proofs). Each is one step. It is friction between a statement written
  with `-` and a proof that produces `+ -`. Row 1 of table A, stated with
  `+ -`, removes most of it.
- **Mirroring a one-sided fact by commuting** (17). The mirrored lemma
  exists in each case.
- **Turning `≤` on the natural numbers into an equation with a witness**
  (10). This is unpacking a "there exists", not algebra.
- **Pushing the successor out of a sum** (7). It is the shape of an
  induction step.

### The thirteen moves of Part 2 against the evidence

Seen: cancel a common term, move a term across, add two inequalities, move
a term across `≤`, split an absolute value, scale by a positive. Not seen
in either sweep: add two equations, subtract two equations, collect like
terms, isolate a variable, isolate a variable under `≤`, scale by a
negative, cancel a common factor (it appears only in the proofs of the
cancellation lemmas themselves).

## Part 2c. Single steps: the vocabulary

Added later on 8 December 2026, after the user was shown a table of single
algebra steps written by another assistant. His words: "That's sort of table
is what I am looking for. Like add equation. Reciprocate, negate, square,
substitute equation into equation. If they are single step record them and
we make flash cards for them eventually."

So there are two lists. Part 2b holds the moves, which take more than one
step. This part holds the single steps. Flashcards for them are wanted
eventually and are not started.

The rows are the steps of that table, checked against `Aim/`. Three of its
side conditions were incomplete and are corrected here (add to both sides,
reciprocate, square). Its Mathlib tactics (`linarith`, `gcongr`,
`positivity`, `linear_combination`) and its lemmas about Mathlib's real
numbers are left out: the project has neither.

How to read the columns:

- **Direction.** "→" is the step; "←" is the step undone. Where the two
  need different things, both are given.
- **Result.** "and" is opened with `obtain ⟨h₁, h₂⟩ := …`; "or" is split
  with `rcases … with h | h`.
- **In `Aim/`.** "Lean" means the step is a term of Lean itself and needs no
  lemma. "Proved" and "hole" give the state of the lemma on 8 December 2026.

### Equations

| Step | Form | Direction and side condition | Result | In `Aim/` |
| --- | --- | --- | --- | --- |
| Add to both sides | `a = b → a + c = b + c` | → always; ← needs cancellation | equation | → Lean: `congrArg (· + c) h`. ← `add_right_cancel`, proved. The "if and only if" form is not stated. |
| Multiply both sides | `a = b → a * c = b * c` | → always; ← needs `c ≠ 0` | equation | → Lean: `congrArg (· * c) h`. ← `mul_right_cancel₀`, proved. |
| Negate both sides | `a = b → -a = -b` | → always; ← needs negation to cancel | equation | → Lean: `congrArg`. The "if and only if" form is not stated. |
| Add two equations | `a = b → c = d → a + c = b + d` | → | equation | Lean: `congrArg₂ (· + ·) h₁ h₂`. |
| Subtract two equations | `a = b → c = d → a - c = b - d` | → | equation | Lean: `congrArg₂ (· - ·) h₁ h₂`. |
| Multiply two equations | `a = b → c = d → a * c = b * d` | → | equation | Lean: `congrArg₂ (· * ·) h₁ h₂`. |
| Substitute an equation | `a = b`, `P a` give `P b` | both ways | statement | Lean: `rw [h] at hp`, or `h ▸ hp`. |
| Apply a function | `a = b → f a = f b` | → always; ← needs `f` injective | equation | Lean: `congrArg f h`. |
| Swap the sides | `a = b ↔ b = a` | both ways | equation | Lean: `h.symm`. |
| Move a term across | `x + a = b ↔ x = b - a` | both ways; group laws | equation | `add_eq_iff_eq_sub`, proved. |
| Move a factor across | `a * x = b ↔ x = b / a` | both ways; `a ≠ 0` | equation | `mul_eq_iff_eq_div`, proved; `mul_eq_iff_eq_div_right` for the factor on the right. |
| Zero product | `a * b = 0 ↔ a = 0 ∨ b = 0` | both ways; no zero divisors | or | Not stated. |

### Inequalities

| Step | Form | Direction and side condition | Result | In `Aim/` |
| --- | --- | --- | --- | --- |
| Add to both sides | `a < b → a + c < b + c` | both ways | inequality | `add_lt_add_left`, proved; `add_lt_add_iff_right`, hole. For `≤`: `add_le_add_left`, proved; `add_le_add_iff_right`, hole. |
| Subtract from both sides | `a < b → a - c < b - c` | both ways | inequality | `sub_lt_sub_right`, hole. |
| Scale by a positive | `a < b → a * c < b * c` | both ways; `0 < c` | inequality | `mul_lt_mul_of_pos_right`, hole; `mul_lt_mul_iff_of_pos_right`, hole. |
| Scale by a negative | `a < b → b * c < a * c` | both ways; `c < 0`; the order flips | inequality | `mul_lt_mul_of_neg_right`, hole. |
| Divide by a positive | `a / c < b / c ↔ a < b` | both ways; `0 < c` | inequality | `div_lt_div_iff_of_pos_right`, hole. |
| Negate both sides | `a < b ↔ -b < -a` | both ways; the order flips | inequality | `neg_lt_neg`, `neg_lt_neg_iff`, holes. |
| Reciprocate | `a < b → 1 / b < 1 / a` | → needs `0 < a`; ← needs `0 < a` and `0 < b`; the order flips | inequality | Not stated. |
| Add two inequalities | `a < b → c ≤ d → a + c < b + d` | → | inequality | `add_le_add`, proved; `add_lt_add` and the two mixed forms, holes. |
| Subtract crosswise | `a < b → c < d → a - d < b - c` | → | inequality | `sub_lt_sub`, hole. |
| Multiply two inequalities | `a < b → c ≤ d → a * c < b * d` | → ; needs `0 < c` and `0 ≤ b` | inequality | `mul_lt_mul`, hole; `mul_lt_mul'` has `≤` first and `<` second, hole. |
| Chain | `a < b → b ≤ c → a < c` | → | inequality | `lt_of_lt_of_le`, `lt_of_le_of_lt`, proved. |
| Weaken | `a < b → a ≤ b` | → | inequality | `le_of_lt`, proved. |
| Negate a comparison | `¬ a < b ↔ b ≤ a` | both ways; total order | inequality | `not_lt`, `not_le`, proved. |
| Move a term across | `a < c - b ↔ a + b < c` | both ways | inequality | `lt_sub_iff_add_lt`, `sub_lt_iff_lt_add`, holes. The `≤` forms are not stated (Part 2b, row 12). |
| Clear a denominator | `a / c < b ↔ a < b * c` | both ways; `0 < c` | inequality | `div_lt_iff₀`, `lt_div_iff₀`, `div_le_iff₀`, `le_div_iff₀`, holes. |
| Apply an increasing function | `a < b → f a < f b` | → ; ← if strictly increasing | inequality | Not looked for. |

### Absolute value, max and min

| Step | Form | Result | In `Aim/` |
| --- | --- | --- | --- |
| Open `abs x < a` | `abs x < a ↔ -a < x ∧ x < a` | and | `abs_lt`, hole; `abs_le` for `≤`, hole. |
| Open `a < abs x` | `a < abs x ↔ a < x ∨ a < -x` | or | `lt_abs`, hole. |
| Open `abs x = a` | `abs x = a ↔ x = a ∨ x = -a`, for `0 ≤ a` | or | Not stated. |
| Split on the sign | `abs x = x` or `abs x = -x` | or | `lt_or_ge`, hole; then `abs_of_nonneg`, `abs_of_neg`, holes. |
| Triangle inequality | `abs (a + b) ≤ abs a + abs b` | inequality | `abs_add_le`, hole. |
| Reverse triangle inequality | `abs (abs a - abs b) ≤ abs (a - b)` | inequality | `abs_abs_sub_abs_le_abs_sub`, hole. |
| Open `max b c < a` | `max b c < a ↔ b < a ∧ c < a` | and | `max_lt_iff`, hole. |
| Open `min b c < a` | `min b c < a ↔ b < a ∨ c < a` | or | `min_lt_iff`, hole. |
| Open `a < min b c` | `a < min b c ↔ a < b ∧ a < c` | and | `lt_min_iff`, hole. |
| Open `a < max b c` | `a < max b c ↔ a < b ∨ a < c` | or | `lt_max_iff`, hole. |

### Waiting for powers and roots

The project has no `^` and no square root yet (the square root is step 44
of the order of work). These steps of the table wait for them:

- square both sides of an equation; undo it (`a = b ∨ a = -b`, needs no
  zero divisors; `a = b` when both are nonnegative);
- cube both sides (both ways, no side condition);
- square both sides of an inequality (→ needs `0 ≤ a`; ← needs `0 ≤ b` as
  well); the form for any sign, through `abs`;
- take the square root of both sides, and clear a square root from one side
  (each with its nonnegativity condition);
- `abs x` squared is `x` squared;
- the cube root, which needs its own definition for negative elements.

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
| group, abelian group | `AddGroup`, `AddCommGroup`; `Group`, `CommGroup` (added 8 December 2026, after this note) |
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
  `IsAddLEAddLeft` and `IsMulPos`.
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
- Settled on 8 December 2026 by the user's instruction to implement
  Part 1b: each property is defined once for any operation, the class for
  `+` says it of `+`, and `addition X` is a name. What is still open there:
  the inverse and cancellation laws for a general operation, and a file in
  each number system that states the general laws of its `+` and `*`. The
  natural numbers have that file for `+` since 8 December 2026
  (`Satisfies/NaturalNumberAddition.lean`), and for `*` since 26 December
  2026 (`Satisfies/NaturalNumberMultiplication.lean`).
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
