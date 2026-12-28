# Algebra: laws, rungs and certificates

Written 15 December 2026, revised the same day for Mathlib's names. Steps
1 to 3 of its order of work were written into `Aim/` that day, on the
user's word; the section "Done" says what was built and where it differs
from the text above it. Backlog item:
[ALG-005](../TODO.md#alg-005--arithmetic-lemmas-filed-by-law-and-by-rung).

## Asked for

The user, 15 December 2026: "Develop a design with an example that will
allow us to have common names in Algebra as a stable interface, think
add_comm where each constructed number would have to prove they satisfy
them. Then the moer generaic things like add_left etc. across our
[Field][orderedFieled] etc... as well as our [Add][..Cancelable...] etc.
Lets plan first".

And of the names, later that day: "For these it is important that the
naming match mathlibs as close as possible. So lets go with mathlibs
names."

## What is wrong today

An arithmetic lemma is stated in one of three ways, and nothing says which.

| Where | Hypothesis | Lemmas |
|---|---|---:|
| [Operation.lean](../Aim/Algebra/Theorems/Operation.lean) | a list of law classes, up to nine | 80 |
| [Field.lean](../Aim/Algebra/Theorems/Field.lean) | `[Field F]` | 66 |
| `Theorems/OrderedField/` | `[OrderedField F]` | 323 |
| `NumberSystems/NaturalNumbers/Theorems/` | the contract, in `namespace NaturalNumbers` | its own |

No lemma asks for a middle bundle, though five exist. Nothing joins an
order to `+` or `*` below the ordered field, and there is no ring. So the
integers, when they come, can use none of the 389 lemmas stated for a
field.

## The design: three kinds of statement

Every arithmetic statement is one of three kinds. Its kind fixes what it
may assume and where it lives.

| Kind | What it is | It assumes | Example |
|---|---|---|---|
| **Law** | one equation or inequality that a structure is asked to have | exactly its own class | `add_comm` asks `[Add X] [IsAddComm X]` |
| **Derivation** | a proof of one law from other laws, followed by the instance | exactly what its proof uses | `add_zero_of_add_comm`, then `instance : IsAddZero X` |
| **Derived lemma** | everything else | the weakest structure that proves it, under Bourbaki's name | `add_left_comm` asks `[AddCommAssocMagma X]`, which Mathlib spells `[AddCommSemigroup X]` (since 27 December 2026; before that the example read `[AddCommMonoid X]`) |

A **rung** is a bundle in `Structures/`: a class that `extends` law classes
and lower rungs and has no field of its own.

A **certificate** is an instance with no field written by hand: a number
system at its highest rung, or one rung at the rung below.

The laws are the stable interface. A number system proves each law of its
rung once, in its own namespace, and declares the instance on the next
line. That is the whole of its duty to the algebra. Every derived lemma at
or below its rung then applies to it under the lemma's one name.

This is the pattern [OrderRelations.lean](../Aim/OrderTheory/OrderRelations.lean)
already follows for `le_refl`, `le_trans`, `le_antisymm` and `le_total`,
and that finding E-01 put in place for `add_zero`, `zero_add` and the two
cancellations. The design applies it to the rest.

### Why a rung and not a list of laws

A lemma stated for a list of laws is the most general, and it is what
`Operation.lean` does. Three costs: the binder line is as long as the
definition of an abelian group and is repeated on every lemma; it does not
say which structure the lemma belongs to; and a lemma that cites another
must carry the union of both lists. A rung names the structure once.

What is given up: a structure that has the laws but no certificate cannot
use a derived lemma. Checked: a bare `[Add X] [Zero X] [IsAddAssoc X]
[IsAddComm X] [IsZeroAdd X] [IsAddZero X]` is refused by a lemma that asks
`[AddCommMonoid X]`. The remedy is one line, the certificate. Laws and
derivations still accept the bare list.

## The ladder, with Mathlib's names

![The algebra ladder](assets/algebra-ladder.svg)

The names were looked up in the pinned Mathlib (`validation/mathlib`, Lean
v4.32.1, Mathlib revision `520045ab`) on 15 December 2026.

**Mathlib has no ordered bundle.** `OrderedAddCommGroup`,
`OrderedCommRing`, `LinearOrderedCommRing`, `LinearOrderedField` and nine
more of that family are absent from the pinned Mathlib. An ordered
structure is written there as three binders: the algebra, the order, and a
mixin that says the two agree. So "Mathlib's names" for the ordered rungs
means that spelling, and the four ordered bundles of the first draft are
dropped. (That "Mathlib's names" means this is Claude's reading of his
words.)

| Part | Mathlib's name | In the project today | Change |
|---|---|---|---|
| algebra | `AddCommMonoid`, `AddCancelCommMonoid`, `AddCommGroup`, `CommSemiring`, `Field` | the same names | none |
| algebra | `CommRing` | none | **add** |
| order | `LinearOrder` | `TotalOrder` and `LEDecidable`, two classes | **add** `LinearOrder` as the two together |
| mixin | `IsOrderedAddMonoid`: `a ≤ b → a + c ≤ b + c` | `IsAddLEAddLeft` (then named `IsAddLEAddRight`), on bare `+` and `≤` | **add**; the bare law stays under the contracts |
| mixin | `IsOrderedCancelAddMonoid`: and `a + b ≤ a + c → b ≤ c` | none | **add**; derived where there is cancellation |
| mixin | `IsStrictOrderedRing`: and `0 ≤ 1`, `0 ≠ 1`, `b < c → 0 < a → a * b < a * c` | `IsMulPos` | **add** |

What each number system reaches:

| | algebra | order | mixin |
|---|---|---|---|
| ℕ | `CommSemiring`, `AddCancelCommMonoid` | `LinearOrder` | `IsStrictOrderedRing` |
| ℤ | `CommRing` | `LinearOrder` | `IsStrictOrderedRing` |
| ℚ | `Field` | `LinearOrder` | `IsStrictOrderedRing` |
| ℝ | `Field` | `LinearOrder`, order complete | `IsStrictOrderedRing` |

Mathlib declares `IsStrictOrderedRing` for each of `ℕ`, `ℤ`, `ℚ` and `ℝ`;
checked by `inferInstance`.

### The filing rule

Read the symbols in the statement.

| The statement mentions | Binders |
|---|---|
| `+`, `0` | `[AddCommMonoid X]`; `[AddCancelCommMonoid X]` if a summand is cancelled |
| and `-a` or `a - b` | `[AddCommGroup X]` |
| `+` and `*` | `[CommSemiring X]` |
| `+`, `*` and `-a` | `[CommRing X]` |
| `a⁻¹` or `a / b` | `[Field F]` |
| any of the above and `≤`, `<`, `max`, `min`, `abs` | the same, then `[LinearOrder X]`, then `[IsOrderedAddMonoid X]` if only `+` meets the order, `[IsStrictOrderedRing X]` if `*` does |

A proof may need more than its statement shows. Then the lemma goes up, and
a comment says which law forced it.

Mathlib files many lemmas lower than this. Its `sub_nonneg` asks
`[AddGroup α] [LE α] [AddRightMono α]`. The project's rule is coarser on
purpose: six algebra rungs, one order, three mixins. A seventh algebra
rung, `AddCommSemigroup` (now `AddCommAssocMagma`, see below), was added on 27 December 2026 at the user's word,
for the lemmas that rearrange a sum and use no zero (`add_add_rev`,
`add_left_comm`, `add_right_comm`, `add_add_add_comm`). It is Mathlib's
binder for them. `AddCommMonoid` does not extend it; an instance in
`Structures/Monoid.lean` says a commutative monoid is one.

Decided the same day, for `Arithmetic/Addition/Basic.lean` and
`Cancellation.lean`: a derived lemma that needs one law asks for the magma
and that law (`[Add R] [IsAddRightCancel R]` for `add_left_inj`,
`[Add R] [Zero R] [IsAddZero R]` for `zero_unique`), and a lemma that needs
two or more asks for the bundle that has them. `Add R` is the magma, and a
law class is one property of it. Each file's docstring has the table.

Superseded in part later the same day, at the user's word: "We should use
the weakest structure that we can to prove something", "We should focus on
how bourbaki develops things", and then "We will use Bourbaki names (with an
Abbrev and comment to the mathlib name), but keep things in the proper
namespaces so they don't clash in validation/". The ladder of one operation
is now built by `extends`, under Bourbaki's names:

| Bourbaki (Algebra I, Chapter I) | Written `+` | Written `*` | Mathlib's name, an `abbrev` |
|---|---|---|---|
| commutative magma, §1, no. 5, p. 7 | `AddCommMagma` | `CommMagma` | the same |
| associative magma, §1, no. 3, p. 4 | `AddAssocMagma` | `AssocMagma` | `AddSemigroup`, `Semigroup` |
| commutative associative magma | `AddCommAssocMagma` | `CommAssocMagma` | `AddCommSemigroup`, `CommSemigroup` |
| unital magma, §2, no. 1, p. 12 | `AddUnitalMagma` | `UnitalMagma` | `AddZeroClass`, `MulOneClass` |
| magma with zero, not named by Bourbaki | | `MagmaWithZero` | `MulZeroClass` |
| monoid, §2, no. 1, p. 12 | `AddMonoid` | `Monoid` | the same |
| commutative monoid | `AddCommMonoid` | `CommMonoid` | the same |

The first five are in `Structures/Magma.lean`; `CommSemiring` extends the
magma with zero. The monoids are in
`Structures/Monoid.lean`. `AddMonoid` extends `AddAssocMagma` and
`AddUnitalMagma`; `AddCommMonoid` extends `AddMonoid` and
`AddCommAssocMagma`, so the instance that joined them is gone. A derived
lemma asks for the weakest of these that proves it: `add_eq_iff_swap` asks
`[AddCommMagma X]`, `zero_unique` asks `[AddUnitalMagma R]`. Cancellation
stays a property beside the ladder (`[Add R] [IsAddRightCancel R]`), as in
Mathlib. A law still asks for its own class, so that a statement which lists
its laws can cite it. An `abbrev` gives the class a second name for binders,
instances and `extends`; it does not give the projections a second name, so
`AddSemigroup.toAdd` is written `AddAssocMagma.toAdd`. The comparison of the
two sources is in the working notes, Q644.

`Theorems/Operation.lean` was restated the same way, at the user's word:
its lemmas of `-x` and `a - b` ask `[AddGroup R]` or `[AddCommGroup R]`,
and its lemmas of `x⁻¹` and `a / b` ask `[CommGroupWithZero R]`, a class in
`Structures/Group.lean` that a field is an instance of. Its docstring has the table. Where Mathlib is at
the same height the binders agree word for word, apart from Mathlib's
`PartialOrder` where it does not need totality:
`neg_le_neg` is `[AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]`.

## The worked example

Compiled on 15 December 2026 against the project, in two scratch files
that are not kept: first with four ordered bundles, then in Mathlib's
spelling. What follows is the second.

**A law and its short name.** The class exists; the short name is new.

```lean
theorem add_comm {X : Type u} [Add X] [IsAddComm X] (a b : X) :
    a + b = b + a := by
  exact IsAddComm.add_comm a b
```

It applies, as `add_comm a b`, to a bare `[Add X] [IsAddComm X]`, to
`[AddCommMonoid X]`, `[AddCommGroup X]`, `[Field F]`, `[OrderedField F]`,
`[CompleteOrderedField F]`, `[NaturalNumbers N]` and `LeanNat`.

Inside `namespace NaturalNumbers` the name `add_comm` still means the
theorem proved by induction, `NaturalNumbers.add_comm`. Outside it means
the law. The two do not collide.

**The new classes.**

```lean
class CommRing (X : Type u)
    extends CommSemiring X, AddCommGroup X

class LinearOrder (X : Type u)
    extends TotalOrder X, LEDecidable X

class IsOrderedAddMonoid (X : Type u) [AddCommMonoid X] [Preorder X] : Prop where
  add_le_add_left : ∀ a b : X, a ≤ b → ∀ c : X, a + c ≤ b + c

class IsOrderedCancelAddMonoid (X : Type u) [AddCommMonoid X] [Preorder X] : Prop
    extends IsOrderedAddMonoid X where
  le_of_add_le_add_left : ∀ a b c : X, a + b ≤ a + c → b ≤ c

class IsStrictOrderedRing (X : Type u) [CommSemiring X] [PartialOrder X] : Prop
    extends IsOrderedCancelAddMonoid X, IsZeroNeOne X where
  zero_le_one : (0 : X) ≤ 1
  mul_lt_mul_of_pos_left : ∀ a : X, 0 < a → ∀ b c : X, b < c → a * b < a * c
```

`IsZeroNeOne` was added when the class was written into `Aim/`. Mathlib's
class has `Nontrivial`, and without `0 ≠ 1` the rung cannot prove `0 < 1`.

**A derivation.** With cancellation and a total order, the converse law
follows, so no number system has to prove it.

```lean
theorem le_of_add_le_add_left_of_cancel {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X]
    (a b c : X) (h : a + b ≤ a + c) : b ≤ c := by
  rcases le_total b c with hbc | hcb
  · exact hbc
  · have h1 : c + a ≤ b + a := IsOrderedAddMonoid.add_le_add_left c b hcb a
    rw [add_comm c a, add_comm b a] at h1
    have heq : a + b = a + c := le_antisymm h h1
    have hbc : b = c := add_left_cancel a b c heq
    rw [hbc]
    exact le_refl c

instance {X : Type u} [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] :
    IsOrderedCancelAddMonoid X :=
  { le_of_add_le_add_left := le_of_add_le_add_left_of_cancel }
```

**The certificates.**

```lean
instance {X : Type u} [AddCommGroup X] : AddCancelCommMonoid X := { }
instance {F : Type u} [Field F] : CommRing F := { }
instance {F : Type u} [OrderedField F] : LinearOrder F := { }
instance {F : Type u} [OrderedField F] : IsOrderedAddMonoid F :=
  ⟨IsAddLEAddLeft.add_le_add_left⟩
instance {F : Type u} [OrderedField F] : IsStrictOrderedRing F :=
  { zero_le_one := zero_le_one
    mul_lt_mul_of_pos_left := fun _ ha _ _ hbc => mul_lt_mul_of_pos_left hbc ha }
instance {N : Type u} [NaturalNumbers N] : LinearOrder N := { }
instance {N : Type u} [NaturalNumbers N] : IsOrderedAddMonoid N :=
  ⟨IsAddLEAddLeft.add_le_add_left⟩
```

The first line was missing from the project and the example did not
compile without it: an abelian group has cancellation, and
[Group.lean](../Aim/Algebra/Structures/Group.lean) records that the
instance was never declared.

**Two derived lemmas, with the binders Mathlib would write.**

```lean
theorem add_lt_add_left {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (hab : a < b) (c : X) : a + c < b + c := by
  rw [IsLTIffLENotLE.lt_iff_le_not_le] at hab ⊢
  have hle : a + c ≤ b + c := IsOrderedAddMonoid.add_le_add_left a b hab.1 c
  refine ⟨hle, ?_⟩
  intro hge
  have heq : a + c = b + c := le_antisymm hle hge
  have hab' : a = b := add_right_cancel c a b heq
  apply hab.2
  rw [hab']
  exact le_refl b

theorem sub_nonneg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X} :
    0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := IsOrderedAddMonoid.add_le_add_left 0 (a - b) h b
    rw [zero_add, sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := IsOrderedAddMonoid.add_le_add_left b a h (-b)
    rw [IsAddNegCancel.add_neg_cancel] at h1
    exact h1
```

`add_lt_add_left` uses cancellation where the ordered-field proof uses
negation. That is what lets the natural numbers have it.

**What each reaches**, each compiled as an `example`:

| Lemma | ℕ (any system) | `LeanNat` | `OrderedField` | `CompleteOrderedField` | `[CommRing Z] [LinearOrder Z] [IsStrictOrderedRing Z]` |
|---|:-:|:-:|:-:|:-:|:-:|
| `add_lt_add_left` | yes | yes | yes | | yes |
| `sub_nonneg` | | | yes, by `exact` | yes, by `rw` | yes |

A blank is "not tried". `#print axioms` shows no `sorryAx` under the two
lemmas or the derivation. `abs` defined at `[AddCommGroup X]
[LinearOrder X]` as `max x (-x)` is today's `abs` on an ordered field by
`rfl`. The certificate `IsStrictOrderedRing F` cites the project's
`zero_le_one` and `mul_lt_mul_of_pos_left`, and is as proved as they are.

## Two points the example turned up

### Subtraction is defined once, at the group

Today `a - b` is defined for `[Field F]` in
[Structures/Field.lean](../Aim/Algebra/Structures/Field.lean), and a group
has none. A lemma about `-` at the group rung needs it there.

Done: one instance, `instance [AddGroup X] : Sub X := ⟨fun a b => a + -b⟩`,
in `Structures/Group.lean`, and the field's own removed. A field has it
through its certificate. This keeps the rule of `AGENTS.md`: a
construction supplies `-x` and never its own `Sub`.

The first attempt left the field's certificate in `Theorems/Field.lean`,
and two files that import only `Structures/Field.lean` lost `a - b`
(`Structures/PositiveCone.lean`, `Analysis/Sequences/CauchySequences.lean`).
So the certificate `instance [Field F] : AddCommGroup F` moved to
`Structures/Field.lean`, straight after the class, and that file imports
`Theorems/Operation.lean` for the two laws a field is not given. Every
file that has a field has `a - b`, as before. With that, the whole library
builds and no proof was edited.

Division stays at the field. No rung below it has `a⁻¹`.

### The natural numbers need a law the ordered field does not state

`OrderedField` has `mul_pos` as its one law joining `*` and `<`. In a ring
that gives `b < c → 0 < a → a * b < a * c` through `c - b`. The natural
numbers have no `c - b`, so there the second statement has to be proved
directly. It is the law Mathlib put in `IsStrictOrderedRing`, for the same
reason, and for ℕ it is Landau's Theorem 32 (from memory; not
page-checked).

## What a number system proves

The laws of its highest rung, and nothing else. For the natural numbers:

| Law | State in `NaturalNumbers/` |
|---|---|
| `add_assoc`, `add_comm`, `zero_add`, `add_zero` | proved, instances declared |
| `add_left_cancel`, `add_right_cancel` | proved, instances declared |
| `mul_assoc`, `mul_comm`, `one_mul`, `mul_one` | proved, instances declared |
| `mul_add`, `add_mul`, `zero_mul`, `mul_zero` | proved, instances declared |
| `le_refl`, `le_trans`, `le_antisymm`, `le_total`, `lt_iff_le_not_le` | proved, instances declared |
| `add_le_add_left` (`a ≤ b → a + c ≤ b + c`) | proved, instance declared |
| `le_of_add_le_add_left` | free, by the derivation above |
| `zero_le_one` | **not stated** |
| `zero_ne_one` | **not stated** |
| `mul_lt_mul_of_pos_left` | **not stated** |

So the natural numbers have `[AddCancelCommMonoid N] [LinearOrder N]
[IsOrderedCancelAddMonoid N]` today with no new theorem, and are three
theorems from `IsStrictOrderedRing`. Their own theorems stay where they
are, in `namespace NaturalNumbers`: they are the proofs the instances cite.
Nothing is deleted.

The integers will prove these and `add_neg_cancel`. The rationals add
`mul_inv_cancel₀` and `zero_ne_one`. The real numbers add completeness.

## Where the project will still differ from Mathlib

| Point | Mathlib | Project |
|---|---|---|
| a class for one law | none for most; `add_comm` belongs to `AddCommMagma` | `IsAddComm` and its fellows stay; the lemma names are Mathlib's |
| cancellation classes | `IsLeftCancelAdd`, `IsRightCancelAdd` | `IsAddLeftCancel`, `IsAddRightCancel`; could be renamed |
| `IsOrderedAddMonoid` | a second field `add_le_add_right`, with a default proof | one field; the other is a derived lemma |
| `IsStrictOrderedRing` | over `[Semiring R]`; also `mul_lt_mul_of_pos_right`; `Nontrivial` | over `[CommSemiring X]`, the only semiring there is; the right side follows from commutativity; `0 ≠ 1` (`IsZeroNeOne`) in place of `Nontrivial` |
| `LinearOrder` | also carries `max`, `min`, `compare`, decidable `=` and `<` | `TotalOrder` and `LEDecidable`; `max` and `min` defined from them as today |
| `abs` | defined for `[Lattice α] [AddGroup α]` | for `[AddCommGroup X] [LinearOrder X]` |
| an ordered field | `[Field α] [LinearOrder α] [IsStrictOrderedRing α]` | `OrderedField`, the contract (see "Not decided") |
| the inverse of zero | `0⁻¹ = 0` | no value (decided 15 December 2026) |
| explicit arguments | `add_left_cancel {a b c}` | `add_left_cancel (x y z)` in some lemmas |

## What changes in the existing files

| File | Change |
|---|---|
| `Laws/Operation.lean` | two classes and their fields renamed to Mathlib's lemma names: `IsAddNeg.add_neg` to `IsAddNegCancel.add_neg_cancel`, `IsNegAdd.neg_add` to `IsNegAddCancel.neg_add_cancel` |
| `Laws/Ordered.lean` | `IsAddLEAddRight.add_le_add_right` renamed `IsAddLEAddLeft.add_le_add_left`, which is what Mathlib and the project's short name already call that statement |
| `Structures/` | `CommRing` (`Ring.lean`); the three mixins (`Ordered.lean`: they ask for a structure, so they cannot be in `Laws/`, which imports nothing); `Sub` at the group |
| `Theorems/Group.lean`, `Theorems/Ordered.lean` | new: a group declared a cancellative monoid; the derivation of the converse law |
| `OrderTheory/Orders/` | `LinearOrder` |
| `Theorems/Operation.lean` | the law short names that are missing (`add_comm`, `add_assoc`, `mul_comm`, `mul_assoc`, `one_mul`, `mul_add`, `add_neg_cancel`, `mul_inv_cancel₀`); E-01 finished for `mul_one`, `add_mul`, `neg_add_cancel`; each derived lemma's list of classes replaced by its rung |
| `Theorems/Field.lean` | `mul_zero`, `neg_mul`, `mul_sub` and the like to `[CommRing X]`; inverse and division lemmas stay |
| `OrderedField/Addition/` (since 27 December 2026 `Arithmetic/Addition/`) | `[AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X]` |
| `OrderedField/Subtraction/`, `AbsoluteValue/` | `[AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X]`; `abs_mul` at the ring, `abs_inv` and `abs_div` at the field |
| `OrderedField/Multiplication/` | `[CommSemiring X]` or `[CommRing X]`, then `[LinearOrder X] [IsStrictOrderedRing X]` |
| `OrderedField/Division/` | no change |

In each lemma only the binders change. The name, the statement and every
place that cites the lemma stay as they are, because an ordered field has
an instance of each class. The flashcards, the reference sheet and the
tactics name lemmas, not binders.

An open proof costs nothing to move. A proved lemma must still compile
with its new binders; if its proof cites a lemma that has not moved yet,
it waits. So the files go in the order of their imports, lowest first.

## Order of work

Each step builds on its own and can be the last one done.

1. **Law names.** The missing short names, E-01 finished, and the class
   fields renamed to Mathlib's. One-line proofs; no hole.
2. **Classes and certificates.** `CommRing`, `LinearOrder`, the three
   mixins, the derivation of the converse law, and the certificates of the
   example. Tests in `tests/Algebra.lean` and `tests/NaturalNumbers.lean`.
   No hole.
3. **`Sub` at the group.**
4. **Binders, file by file**, in import order: `Operation.lean`,
   `Addition/`, `Subtraction/`, `AbsoluteValue/`, `Field.lean`,
   `Multiplication/`. `abs` moves to the group with its file (this closes
   ALG-002).
5. **The natural numbers at `IsStrictOrderedRing`:** three theorems.
6. **The move** of each lemma into `Aim/Algebra/Arithmetic/`, after its
   binders have changed.

Steps 1 to 3 add definitions and one-line proofs only, and are done. Step 4
is where a proof of the user's can stop compiling.

## Evidence

- Mathlib's names: two files compiled in `validation/mathlib`. One reports,
  for each of 37 class names, whether the pinned Mathlib has it; one prints
  the four mixin classes and `LinearOrder`, and the binders of ten lemmas.
- The design: `lake env lean` on the scratch file in Mathlib's spelling
  exits 0 with no error and no warning. It holds the five classes, the
  derivation, seven certificates, two derived lemmas with proofs and ten
  `example` lines.
- The first draft's file, with four ordered bundles, also compiled; from it
  come the checks on `add_comm` as a law, on the two `Sub` instances and
  on the bare list of laws.

Not compiled: `IsStrictOrderedRing` for the natural numbers; removing the
field's `Sub`; the class-field renames; any change to a file under `Aim/`;
a full build with a root `add_comm` present (a file that writes `add_comm`
unqualified outside `namespace NaturalNumbers` could now mean the law).

## Done: steps 1 to 3 (15 December 2026)

The user: "Yes, write them".

**Step 1, law names.** In `Theorems/Operation.lean`:

- New short names, each asking for its class only: `add_assoc`, `add_comm`,
  `mul_assoc`, `mul_comm`, `one_mul`, `mul_add`, `add_neg_cancel`,
  `mul_inv_cancel₀`.
- E-01 finished: `neg_add_cancel`, `mul_one` and `add_mul` now ask for
  `IsNegAddCancel`, `IsMulOne` and `IsAddMul`. Their old proofs are the
  derivations `neg_add_cancel_of_add_comm`, `mul_one_of_mul_comm` and
  `add_mul_of_mul_comm`, and each instance cites its derivation.
- Three laws renamed to Mathlib's lemma names, and their classes with
  them, so that a class is still `Is` and the name of its law:

  | Was | Is |
  |---|---|
  | `IsAddNeg.add_neg` | `IsAddNegCancel.add_neg_cancel` |
  | `IsNegAdd.neg_add` | `IsNegAddCancel.neg_add_cancel` |
  | `IsAddLEAddRight.add_le_add_right` | `IsAddLEAddLeft.add_le_add_left` |

  The fields were renamed first and the classes later the same day, when
  the user said: "Make the names match correctly. Like IsAddNegCancel etc
  is fine. Change the names and citations and flashcards." 138 citations
  in 30 files: the Lean sources, the tests, the flashcard deck, the two
  TeX sources under `output/pdf/` and the documents that describe the
  present state. Only the name changed in each. The working notes and the
  backlog entries dated before that day keep the old names.

Left as they were: `inv_mul_cancel` (the group law with `*`, still stated
with commutativity) and the fields `IsMulInv.mul_inv`, `IsInvMul.inv_mul`
and `IsMulInvCancel.mul_inv_cancel`.

**Step 2, classes and certificates.**

| File | Holds |
|---|---|
| `Structures/Ring.lean` | `CommRing` |
| `Structures/Ordered.lean` | `IsOrderedAddMonoid`, `IsOrderedCancelAddMonoid`, `IsStrictOrderedRing` |
| `OrderTheory/Orders/LinearOrder.lean` | `LinearOrder` |
| `Theorems/Group.lean` | an abelian group is an `AddCancelCommMonoid` |
| `Theorems/Ordered.lean` | `le_of_add_le_add_left_of_cancel` and its instance |
| `Theorems/Field.lean` | a field is a `CommRing` |
| `Structures/Field.lean` | an ordered field is a `LinearOrder` |
| `Theorems/OrderedField/Satisfies/` (removed later on 27 December 2026; both are parents of `OrderedField` now) | an ordered field is an `IsOrderedAddMonoid` and an `IsStrictOrderedRing` |
| `NaturalNumbers/Satisfies/LinearOrder.lean`, `IsOrderedAddMonoid.lean` | the natural numbers are both |

The three certificates of a mixin have names
(`OrderedField.instIsOrderedAddMonoid`,
`NaturalNumbers.instIsOrderedAddMonoid`,
`OrderedField.instIsStrictOrderedRing`). Lean gave the first two the same
automatic name and refused the second.

**Step 3, `Sub` at the group.** As in "Subtraction is defined once" above.

**How proved the certificates are** (`#print axioms`):

| Certificate | Rests on |
|---|---|
| an ordered field is an `IsOrderedAddMonoid` | no axiom |
| `le_of_add_le_add_left_of_cancel` | no axiom |
| the natural numbers are an `IsOrderedAddMonoid` | `propext` only |
| an ordered field is an `IsStrictOrderedRing` | `sorryAx`: it cites `mul_lt_mul_of_pos_left`, whose proof uses `sub_pos`, an open exercise, and `zero_le_one`, which rests on `mul_self_nonneg` |

**Evidence.** `lake build` passes (266 jobs; 256 before). All 17 files
under `tests/` compile; `tests/Algebra.lean` and
`tests/NaturalNumbers.lean` have the new checks. `check_conventions.py`,
`build_notation.py --check` and the flashcard validator pass. The
validation project against Mathlib builds. No `sorry` was added and no
proof was edited beyond the renamed citations.

## Done in part: step 4, for `Addition/` and `Subtraction/` (15 December 2026)

The user: "Yes, change them", to "Should I change the binders in
Addition/ and Subtraction/ now?"

**What changed.** The 117 lemmas of the two folders (`Addition.lean` 16,
`AdditionSigns.lean` 36; these two are now `Order.lean` and `Signs.lean`
under `Arithmetic/Addition/`; `Negation.lean` 34, `Subtraction.lean` 31) and the
two rule sections of their `Rules.lean` files:

```lean
-- before
lemma sub_nonneg {F : Type u} [OrderedField F] {a b : F} :
-- after, in Subtraction/
lemma sub_nonneg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X} :
-- after, in Addition/
lemma add_le_add_iff_left {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b c : X} :
```

The type is written `X` throughout, in the binders and in the English
statements. `Addition.lean` imports the certificate
`Satisfies/IsOrderedAddMonoid.lean`, so every file above it has the classes
and an ordered field has the instances.

**Proofs.** Three citations in `Addition.lean` changed name, from the
ordered field's axiom `IsAddLEAddLeft.add_le_add_left` to the mixin's law
`IsOrderedAddMonoid.add_le_add_left`; the arguments are the same.

**Five proofs in `Addition.lean` were replaced.** They added `-c` to both
sides, and a monoid has no `-c`. `Addition/` was first put at the group so
that they stood; the user then said "Lower it". Each now cancels `c`:

| Lemma | Proof now |
|---|---|
| `le_of_add_le_add_left` | the law `IsOrderedCancelAddMonoid.le_of_add_le_add_left` |
| `le_of_add_le_add_right` | commutativity twice, then the same law |
| `add_lt_add_right` | his proof, with the eight lines that added `-c` replaced by `le_of_add_le_add_left` |
| `lt_of_add_lt_add_right` | `<` unfolded to "`≤` and not `≥`"; `le_of_add_le_add_right` and `add_le_add_left` |
| `lt_of_add_lt_add_left` | the same, with `le_of_add_le_add_left` and `add_le_add_right` |

His proofs are in commit `bf2d607`. The natural numbers have the folder's
lemmas: seven checks in `tests/NaturalNumbers.lean`.

**Evidence.** `lake build` passes (276 jobs). The 18 files under `tests/`
compile. `check_conventions.py`, `build_notation.py --check` and the
flashcard validator pass. Compiled in scratch: the route for `sub_nonneg`
at the new rung; `add_both_sides`, `cancel_add` and `aim_sub_order` at the
new rung; an ordered field reaching the lemmas by `exact`, by `rw` and
through a tactic; `[CommRing Z] [LinearOrder Z] [IsStrictOrderedRing Z]`
reaching `add_lt_add_left` and `neg_le_self`. No `sorry` was added.
`lt_of_add_lt_add_right`, `lt_of_add_lt_add_left` and
`add_lt_add_iff_right` no longer rest on `sorryAx`; `add_lt_add_right`
still does, through `lt_of_le_not_ge` in order theory. Not run: the
validation project against Mathlib.

**Left of step 4.** `Operation.lean`, `AbsoluteValue/`, `Field.lean`,
`Multiplication/`.

## The diagram

[assets/algebra-ladder.svg](assets/algebra-ladder.svg) is generated by
[scripts/render_algebra_ladder.py](../scripts/render_algebra_ladder.py).
The positions and the routes of the arrows come from the compound Sugiyama
layout of the sibling repository `appsec-review`
(`appsec_review.threat_model.layout.layout_dfd`), so the script is run with
that repository's Python:

```powershell
F:\repos\appsec-review\.venv\Scripts\python.exe scripts\render_algebra_ladder.py
```

That layout puts a node in one of four columns by its data-flow kind. It
does not compute the layers from the arrows. The ladder is five deep, so
`AddCommMonoid` and `AddCancelCommMonoid` share the first column.

## Done: step 6 for four folders, 27 December 2026

The files of `Theorems/OrderedField/Subtraction/`, `Multiplication/`,
`Division/` and `AbsoluteValue/` moved whole to `Aim/Algebra/Arithmetic/`.
`Theorems/Operation.lean` was split by operation and deleted.

| Folder | `Basic.lean`, from `Operation.lean` | The files that moved |
|---|---|---|
| `Subtraction/` | 49 statements of `-x` and `a - b` | `Negation.lean`, `Order.lean` (was `Subtraction.lean`), `Rules.lean` |
| `Multiplication/` | 10 statements: the laws of `*`, the two derivations, the uniqueness of `1` | `Order.lean` (was `Multiplication.lean`), `Signs.lean`, `Rules.lean`, `NumeralRules.lean` |
| `Division/` | 14 statements of `x⁻¹` and `a / b` | `Inverse.lean`, `Order.lean` (was `Division.lean`), `Halves.lean`, `Rules.lean` |
| `AbsoluteValue/` | none | `AbsoluteValue.lean`, `Rules.lean` |

This went ahead of the rule "a lemma moves after its binders have changed"
for `Multiplication/`, `Division/` and `AbsoluteValue/`, whose lemmas still
ask `[OrderedField F]`. The user asked on 27 December 2026 for the
arithmetic to be in one place. The binders change in place from here.

Not moved: `Theorems/Field.lean`. Its lemmas are stated for a field and it
holds the derivations that make a field a commutative ring.

## Done: the field on the ladder, 27 December 2026

The user, 27 December 2026: "The Field is a .... it is a real algebraic
object it should be with the algebra objects."

| Class | Before | Now |
|---|---|---|
| `CommGroupWithZero` | commutative monoid, absorbing zero, inverse off zero | the same with `0 ≠ 1`, and it defines `a / b` as `a * b⁻¹` |
| `Field` | sixteen parents: six operations and ten laws | `extends CommRing F, CommGroupWithZero F` |
| `OrderedField` | `Field`, `TotalOrder`, `LEDecidable`, two laws | `extends Field F, LinearOrder F, IsStrictOrderedRing F` |

**The textbook list still certifies.** The ladder asks a field for five
laws a textbook proves: `a + 0 = a`, `-a + a = 0`, `a * 1 = a`,
distributivity from the right, and that `0` absorbs. Each has a derivation
followed by an instance. The last was the field's lemma `mul_zero`; it is
now `mul_zero_of_mul_add`, with the laws its proof uses as binders, and
`zero_mul_of_mul_comm` beside it. So `instance : Field Q := { }` compiles
for a type that has registered the ten textbook laws. `tests/Algebra.lean`
has the example, and the example that the same list without negation does
not give `a * 0 = 0`.

**Point 2 of "Not decided" is settled:** `OrderedField` stays a class, and
it is Mathlib's three binders in one: `Field`, `LinearOrder`,
`IsStrictOrderedRing`. It has no law of its own, and the two certificates
of `Satisfies/` are gone because they are parents. A statement made for
`[Field F] [LinearOrder F] [IsStrictOrderedRing F]` applies to an ordered
field, and one made for `[OrderedField F]` applies to a type with the three.

**`Theorems/Field.lean` is gone.** Its statements, by the structure each
now asks for:

| Structure | File | Statements |
|---|---|---|
| its own class (laws) | `Multiplication/Basic.lean` | `mul_zero`, `zero_mul` |
| the laws the proof uses (derivations) | `Multiplication/Basic.lean` | `mul_zero_of_mul_add`, `zero_mul_of_mul_comm` |
| `[CommAssocMagma R]` | `Multiplication/Basic.lean` | `mul_left_comm`, `mul_right_comm`, `mul_mul_mul_comm` |
| `[MagmaWithZero R]` | `Multiplication/Basic.lean` | `mul_eq_zero_of_left`, `mul_eq_zero_of_right` |
| `[AddGroup R]` | `Subtraction/Basic.lean` | `sub_eq_add_neg` |
| `[CommRing R]` | `Multiplication/Ring.lean` | 11: `neg_mul`, `mul_neg`, `neg_mul_neg`, `mul_sub`, `sub_mul` (proved), and six open |
| `[CommGroupWithZero R]` | `Multiplication/ZeroDivisors.lean`, `Division/Basic.lean` | 5 and 31: no zero divisors, inverses, quotients |
| `[Field F]` | `Multiplication/ZeroDivisors.lean`, `Division/Field.lean` | 2 and 10: those that use a quotient with `+` or `-x` |

**Absolute value.** `abs` is defined for `[AddGroup X] [LinearOrder X]`.
Step 4 is done for `AbsoluteValue/`: 45 lemmas at the ordered abelian
group, 7 at the strictly ordered ring, 3 at the ordered field.

**Step 4 for `Multiplication/`, done on an open exercise.** Its 62 proved
lemmas of order cite `IsMulPos.mul_pos`, directly or through one another.
`IsStrictOrderedRing` has `mul_lt_mul_of_pos_left` as its law, and no proof
in the project got the first from the second. The user, 27 December 2026:
"If we are adding new lemmas. Sorry them they will be good practice." So
`Theorems/Ordered.lean` states

    mul_pos_of_mul_lt_mul_of_pos_left
    [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R] :  0 < a → 0 < b → 0 < a * b

with `sorry`, followed by the instance of `IsMulPos`. All 62 binder lines
changed to `[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]` and every
proof compiled as written. Until the exercise is proved, each of them rests
on `sorryAx`, and so does what cites them: the lemmas of division and
order, and the positive cone of an ordered field.

**What a construction of ℚ or ℝ proves about order.** Either list
certifies:

| List | Laws | How it becomes `IsStrictOrderedRing` |
|---|---|---|
| the ring's | `a ≤ b → a + c ≤ b + c`, `0 ≤ 1`, `0 < a → b < c → a * b < a * c` | it is the class |
| a textbook's | `a ≤ b → a + c ≤ b + c` (`IsAddLEAddLeft`), `0 < a → 0 < b → 0 < a * b` (`IsMulPos`) | the instance of `Theorems/OrderedRing.lean` |

The user, 27 December 2026: "Copy them over". `Theorems/OrderedRing.lean`
has `zero_le_one_of_mul_pos` and `mul_lt_mul_of_pos_left_of_mul_pos`, copies
of his proofs of `zero_le_one` and `mul_lt_mul_of_pos_left`, with the laws
each uses as binders, and the instance after them. `zero_le_one` cites
`mul_self_nonneg`, which rests on four more lemmas. Those five ask for
`[CommRing R] [LinearOrder R] [IsOrderedAddMonoid R] [IsMulPos R]` in place
of `[IsStrictOrderedRing R]`, with no proof edited, so the derivation can
cite them and they are stated once. `Theorems/Ordered.lean` has the
instance that passes `IsAddLEAddLeft` to `IsOrderedAddMonoid`.

The two instances between `IsMulPos` and `IsStrictOrderedRing` point at
each other. Lean's instance search records the goals it has met, so the
pair does not loop; the build and the tests confirm it.

## Done: three presentations of an ordered field, 27 December 2026

The user: "The difference is really the tuple (X, *, *, 0, 1, (< or <=))".

| Class | Primitive | Book | Certificate that it is an `OrderedField` |
|---|---|---|---|
| `OrderedFieldLT` | `<` | Rudin 1.5, 1.17 | `Theorems/OrderedFieldLT.lean`: seven statements, open |
| `OrderedFieldLE` | `≤` | Bourbaki, *Algebra* VI §1, §2 | `Theorems/OrderedFieldLE.lean`: three statements, open |
| `OrderedFieldCone` | a set `P` | Lang, *Algebra* XI §1; Olmsted §202 | `Theorems/PositiveCone.lean`, part 5: from lemmas already proved |

**The contract stays `OrderedField`.** Its order has both relations and the
law that joins them. No book has that tuple; Lean's order classes do, and
the lemmas of the project ask for it.

**How a certificate is built.** The presentation defines the relation it
lacks (`LEOfLT`, `LTOfLE`, or `ConeLT` and `ConeLE`). An instance of
`LinearOrder` takes the given relation and the defined one. Instances of
`IsAddLEAddLeft` and `IsMulPos` follow. Then `instance : OrderedField F :=
{ }`: the laws of a strictly ordered ring are found through
`Theorems/OrderedRing.lean`. So every presentation is certified by the two
textbook laws, and none proves Mathlib's law.

**One presentation for one type.** Each certificate declares an order. A
type given two presentations would have two orders, and nothing says they
agree.

**The strict and the non-strict law.** `IsMulNonneg` is Bourbaki's (OR).
`OrderedFieldLE` has it as its law; `ltOfLE_mul_pos` gets `IsMulPos` from
it, with "no zero divisors". The other direction is the proved lemma
`mul_nonneg`.

## The layout he proposed

The user, 15 December 2026: "These let the operations be defined on the
mixins where they belong and then we'd haev an Arithmetic/Addition
etc.... where we would prove them all. then on Number Constructions
1) prove our method of construction supported what is required (Like how N
takes succ->Addition) 2. Prove that we have proven all of these for us to
satisfy the algebraic contract?"

Yes, with one correction: a mixin holds a law and no operation.

| What | Where it comes from |
|---|---|
| `+`, `*`, `-a`, `a⁻¹`, `0`, `1` | the algebra rung; a construction supplies them |
| `≤`, `<` | `LinearOrder`; a construction supplies them |
| `a - b`, `abs a`, `a / b` | defined once, at the lowest rung that can state them: the group, the group with a linear order, the field |
| that `+` or `*` respects `≤` or `<` | the mixin, a `Prop` with no data |

```
Aim/Algebra/
  Laws/            one class for each law
  Structures/      the rungs, and the mixins
  Arithmetic/
    Addition/        [AddCommMonoid X] ...  then  [LinearOrder X] [IsOrderedAddMonoid X]
    Subtraction/     [AddCommGroup X] ...
    Multiplication/  [CommSemiring X], [CommRing X] ...  then  [IsStrictOrderedRing X]
    Division/        [Field F], [OrderedField F]
    AbsoluteValue/   [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X]

Aim/NumberSystems/<System>/
  Interface/       what a construction must supply
  Constructions/   each construction, certified against the interface
  Theorems/        step 1: each law proved, and its instance declared
  Satisfies/       step 2: the certificates
```

The second half is the layout the natural numbers have today.

**Step 1** is mathematics, and differs for each system: for ℕ, from `succ`
and induction to the two equations of `+` and then its laws (Landau §2 to
§4); for ℤ, from pairs of natural numbers. Each law is followed by its
instance.

**Step 2** is one instance with no field written by hand. Lean accepts it
only if every law of the rung has an instance; when one is missing the
error names it (seen in the example: "Fields missing:
`le_of_add_le_add_left`"). So a certificate that compiles proves that
every law is *stated and registered*. It does not prove that every law is
*proved*: a `sorry` in a theorem passes through. `#print axioms` on the
certificate shows `sorryAx` until the last law is proved, and a line in
`tests/` can hold it to that.

## Decided

- **Names are Mathlib's** (the user, 15 December 2026). Read as: the
  algebra rungs, the mixins, `LinearOrder`, the law names and the class
  fields that carry them.
- **The derived lemmas go in `Aim/Algebra/Arithmetic/`**, one folder for
  each operation, and each lemma moves there after its binders have
  changed (the user, 15 December 2026: "Yes"). This adds a step 6 to the
  order of work: the move, with the flashcards and the documents that
  name the old paths.

## Not decided

1. **`TotalOrder` and `LinearOrder`.** Add `LinearOrder` beside
   `TotalOrder` as "total and decidable", as above, or rename `TotalOrder`.
   Recommended: add it. Order theory has statements about a total order
   that decide nothing.
2. **`OrderedField`.** Mathlib has no name for it. Recommended: keep it as
   the contract that a construction of ℚ or ℝ certifies against, the
   textbook list of axioms, and let the lemmas that divide keep
   `[OrderedField F]`. The other choice is Mathlib's three binders there
   too.
3. **Class names that still differ from Mathlib.** Each of these matches
   its own law, so none is wrong by the project's rule; the law is not
   Mathlib's name.
   - `IsAddLeftCancel` and `IsAddRightCancel`. Mathlib's classes are
     `IsLeftCancelAdd` and `IsRightCancelAdd`; the laws, `add_left_cancel`
     and `add_right_cancel`, already agree.
   - The inverse for `*`. The field's law is `IsMulInvCancel.mul_inv_cancel`
     and Mathlib calls that statement `mul_inv_cancel₀`. The group's laws
     are `IsMulInv.mul_inv` and `IsInvMul.inv_mul`, and Mathlib calls them
     `mul_inv_cancel` and `inv_mul_cancel`. To follow Mathlib here the
     name `IsMulInvCancel` would pass from the field's law to the group's,
     so it is one decision and not three.
4. **Who writes step 4.** The binder is not mathematics, but a proved
   lemma that stops compiling is the user's proof.
5. **The folder name.** `Theorems/OrderedField/` will hold lemmas of
   several rungs. Renaming it touches the flashcards and the documents, as
   ORD-004 did. **Proposed by the user, 15 December 2026:** "we'd haev an
   Arithmetic/Addition etc.... where we would prove them all". Read as one
   folder `Arithmetic/` with a subfolder for each operation, holding every
   derived lemma of that operation at every rung: the 323 of
   `Theorems/OrderedField/` and the arithmetic of `Theorems/Operation.lean`
   and `Theorems/Field.lean`. See "The layout he proposed" above.
   **Settled the same day** ("Yes"): the folder is
   `Aim/Algebra/Arithmetic/`, and a lemma moves into it after its binders
   have changed, so that it moves once. Still open under this point: the
   names of the files inside each operation's folder.
6. **The natural numbers' three theorems** in step 5 (`zero_le_one`,
   `zero_ne_one`, `mul_lt_mul_of_pos_left`): who states them and who
   proves them.

## Addition through the number systems

The user, 27 December 2026: "I want the bourbaki laws hooked up to generic *
operation. Then in arithmetic we define the various operations like addition.
But this is a generic addition. then we have addition on N which proves that
it's addition satisfies things. the generic addition is used in the magma
with certain properties and elements attached to it."

| Layer | Where | What it has |
| --- | --- | --- |
| 1. Laws of one operation | `Aim/Algebra/Operations/`, `Aim/Algebra/Elements/` | Bourbaki's laws of any `op : BinaryOperation X`. No `+`, no `*`, and no import of the classes of `+` and `*`. |
| 2. The generic operation | `Aim/Algebra/Arithmetic/Addition/Addition.lean` | `addition X`, the `op` that any type with `Add X` writes `+`. `Properties.lean` beside it proves that each class of `+` is a law of `addition X`. |
| 3. The magma | `Aim/Algebra/Arithmetic/Addition/PointedMagma.lean` | `additivePointedMagma X`, the tuple `(X, 0, addition X)` for any type with `0` and `+`. Its laws are the certificates of `Aim/Algebra/Structures/PointedMagmaData.lean` (`IsUnital`, `IsMonoid`, `IsCommutative`). `naturalAdditiveMonoid N` is this tuple at `N`. |
| 4. A number system | `Aim/NumberSystems/NaturalNumbers/Satisfies/NaturalNumberAddition.lean` | The proof that `addition N` has the laws of layer 1. |

All four layers are in place for addition, and for multiplication
(`Aim/Algebra/Arithmetic/Multiplication/`, with `multiplicativePointedMagma X`
and `naturalMultiplicativeMonoid N`). No theorem is stated about the generic
tuples.

The natural-number and abstract-addition layout below is implemented. The
later constructions illustrate how to reuse it. Each number system introduces
its own addition, proves that the operation satisfies its defining rule, and
earns the applicable algebraic and order laws. The generic arithmetic library
gives the consequences of those laws.

### The natural-number chapter

| Step | Home under `Aim/NumberSystems/NaturalNumbers/` | Content |
| --- | --- | --- |
| State what characterizes addition | `Interface/NaturalNumbers.lean` | Keep `NaturalNumberAddition` as the Peano system equipped with `+`, `add_base`, and `add_succ`. |
| Establish existence and uniqueness | `Theorems/AdditionCharacterization.lean` | On a Peano carrier `N`, state the two equations for a candidate `op : N → N → N`. Existence and uniqueness are learner exercises. Both statements start from `[PeanoSystem N]`. |
| Supply and certify the operation on a model | `Constructions/<Model>/` and `Constructions/<Model>/Satisfies/` | Define addition on the model, or identify the operation already supplied by an adapter such as `LeanNat`. Prove its defining equations in the model's certificate. An addition-only certificate can be exposed before multiplication, with the full `NaturalNumbers` certificate reusing that same addition data. |
| Prove the natural-number laws | `Theorems/Addition.lean` | From the two equations and induction, establish left identity, the successor equation in the first argument, associativity, commutativity, and left and right cancellation. Keep the existing one-law instances with their proofs. |
| State the properties of the operation | `Satisfies/NaturalNumberAddition.lean` | Connect `addition N` to the general identity and cancellation predicates on each side. The special-element exercises characterize idempotence and invertibility and record the absence of absorbing elements. |
| Certify the additive monoid | `Satisfies/AddCancelCommMonoid.lean` | Assemble the one-law instances into `AddCancelCommMonoid N`. Present `(N, 0, +)` as `naturalAdditiveMonoid` and certify the laws on that same tuple. |
| Add order compatibility | `Theorems/Ordering.lean` and `Satisfies/IsOrderedAddMonoid.lean` | Prove from the natural-number order characterization that adding a common summand preserves `≤`. Register `IsOrderedAddMonoid` after the additive and order certificates are available. |

For existence, fix `a` and use iteration from `a` with step `succ` to
obtain `b ↦ op a b`, or use the direct existence argument from the
natural-number plan. For uniqueness, fix `a` and compare two candidate
operations by induction on `b`. The existence witness can be shared by
constructions that choose to use it. A model with its own addition can prove
the same two equations, and uniqueness identifies its operation with the
witness on that carrier. No new canonical addition instance is needed to state
the characterization. A graph implementation can establish totality and
single-valuedness while producing its candidate function. Uniqueness then
compares whole candidate functions satisfying the defining equations.

The two certificate locations have different inputs. The model's certificate
starts from its representation and supplies the operation and equations. The
number-system certificate starts from the operation and equations and records
the abstract laws proved from them. When a proof is still a learner exercise,
its certificate inherits that proof dependency.

The additive monoid is the first checkpoint and needs only
`NaturalNumberAddition`. The current order certificate uses `NaturalNumbers`,
which also carries multiplication and exponentiation. If the chapter needs
ordered addition before those operations, the order interface it uses should
extend the addition layer with order data and the order characterization by
addition. The full natural-number contract would reuse that order data.

### The generic addition library

Keep individual law classes in `Aim/Algebra/Laws/Operation.lean` and structure
classes in `Aim/Algebra/Structures/`. File derived additive lemmas as follows.

| File under `Aim/Algebra/Arithmetic/Addition/` | Content |
| --- | --- |
| `Addition.lean` | The definition of `addition X`. |
| `Properties.lean` | Connect the additive law classes and elementary equations written using `+` to the properties of `addition X`. |
| `PointedMagma.lean` | The tuple `(X, 0, addition X)`. |
| `Basic.lean` | Identity and rearrangement lemmas, with the monoid or individual laws each family uses. |
| `Cancellation.lean` | Equality cancellation and its `↔` forms, using the relevant cancellation law or a structure that supplies it. |
| `Order.lean` | Translation of inequalities and its converse. Use the order and additive compatibility hypotheses needed by each family. |
| `Signs.lean` | Consequences involving the sign of a sum. Where the proof genuinely uses an additive inverse, use the group lemmas from the negation or subtraction family. |
| `Rules.lean` | Registrations and helper lemmas for the arithmetic tactics. |
| `AdditionAggregator.lean` | Imports and a module docstring explaining the order of the files. |

Generic arithmetic imports the relevant laws and structures. A specific model
or number-system certificate supplies instances at the point of use. For
example, the natural-number proof of associativity earns `IsAddAssoc N`.
`AddCancelCommMonoid N` packages that law with the others, and a generic
rearrangement lemma then applies to `N`. Likewise, the proof in
`Theorems/Ordering.lean` supplies the compatibility used by a generic lemma
such as `add_le_add_iff_right`. This dependency direction lets `Order.lean`
serve natural numbers, ordered groups, and ordered fields through the same
interface. An algebra certificate that builds a stronger interface from
existing ones belongs with the source structure's theorem or certificate files.

The entry point `Aim/Algebra/Operations/Interface/Properties.lean` imports
the predicates about one element from `Elements/Interface/` and defines the
laws of the whole operation: `Associative`, `Commutative`, `HasIdentity`,
the three `Cancellative` laws and the three `InverseOperation` laws. Between
them they have left, right, and two-sided forms of identity, absorption,
cancellability (regularity), and inversion. The inverse-operation predicate takes both a specified identity
element and a specified unary inverse function. For a fact about a single
operation, state the general theorem on that operation. For example,
`BinaryOperation.Commutative.apply_eq_iff_swap` takes `op.Commutative` and
states `op a b = c ↔ op b a = c`. The addition statement `add_eq_iff_swap`
is its specialization. Both proofs are learner exercises. A magma can pass its
`M.IsCommutative` certificate directly, since it says `M.op.Commutative`.
The element predicates live under `Elements/Interface/` and apply to that same
`op`. Whole-operation cancellation quantifies over the cancellability of each
element. The theorem files of `Operations/` and `Elements/` import
`Operations/Interface/Properties.lean` and not `Laws/Operation.lean`, so a
theorem about any `op` cannot use a class of `+` by accident. The new addition bridges and natural-number certificates are learner
exercises.

### Apply the same sequence to later constructions

| Number system | Characterization of the proposed sum | Where the proofs go |
| --- | --- | --- |
| Integers built from pairs | The sum of the classes of `(a, b)` and `(c, d)` is the class of `(a + c, b + d)`. Show that changing the representatives preserves the output class. Every class has a representative, so this rule determines addition on the quotient. | Definition, proof of descent, and uniqueness for this presentation under `Integers/Constructions/<Model>/`. Prove the additive group laws using that rule and register the resulting structure in the model's `Satisfies/` files. |
| Rationals built from fractions | Use the common-denominator formula. Show that the resulting denominator is admissible and that equivalent representatives yield the same sum. The formula on all representatives determines addition. | The corresponding construction and its algebra certificates under `RationalNumbers/Constructions/<Model>/`. |
| Reals built from Cauchy sequences | Add representatives termwise. Show that the sum is Cauchy and that equivalent sequences yield equivalent sums. The rule on all representatives determines addition in this model. | The corresponding construction and its algebra certificates under `RealNumbers/Constructions/<Model>/`. A cut model gives its own defining rule and proofs. |

These rows illustrate possible constructions. A shared number-system contract
can support proofs in `Theorems/` and `Satisfies/` whenever it already exposes
the hypotheses those proofs need. If the contract already extends an algebraic
structure, as `RealNumbers` extends `CompleteOrderedField`, the construction
must earn the required laws before it can certify the number-system contract.
When relating two presentations, put the proof that the comparison preserves
addition beside the comparison map. Uniqueness on a fixed carrier and
preservation across two carriers are distinct statements. The same placement
applies to the embedding into the next number system, for example the theorem
that the embedding from naturals to integers sends `a + b` to the sum of the
images of `a` and `b`.

Use the number-system aggregator's module docstring as the reading guide.
Link to characterization, model certificate, law proofs, algebra certificate,
and the generic results available at that stage. The proof worklist can follow
that same sequence while each Lean declaration has one home.
