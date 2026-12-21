# Set Interfaces

The project's set terminology is based on Herbert B. Enderton's *Elements of
Set Theory*. This file records how the set layer is laid out: one contract,
constructions that certify against it, and one set, `Aim.Set`, that the rest
of the project uses. The layout was settled with the user on 29 November 2026.
On 7 December 2026, the interface files were moved directly under
`Aim/SetTheory/` to shorten imports, for example `Aim.SetTheory.Collection`.
The separation between interfaces, constructions and certificates is unchanged.

## The three roles

| Role | What it is | Where |
|---|---|---|
| Contract | the class `SetInterface`: membership, extensionality, comprehension | `Aim/SetTheory/SetInterface.lean` |
| Construction | one way of building sets that meets the contract | `Aim/SetTheory/Constructions/<Name>/` |
| Certificate | the proof that a construction meets the contract | `Constructions/<Name>/Satisfies/` |

This is the pattern used for the natural numbers: an interface, constructions,
and a certificate owned by each construction.

A set is known through three primitives:

- **membership**, `x ∈ S`;
- **extensionality**: two sets with the same elements are equal;
- **comprehension**: every property of elements determines a set, written
  `{x | p x}`.

Membership alone gives the predicates (`⊆`, `Nonempty`, `Disjoint`). Equality
of sets needs extensionality, and every new set needs comprehension.
Everything else is built from the three: `S ∪ T` is `{x | x ∈ S ∨ x ∈ T}`,
and so on.

## The set everything uses

`Aim.Set X` is the project's set. Orders, number systems and analysis are
stated with it. It is a concrete type, not a class: no theorem carries a
parameter for the implementation of sets.

It is concrete for two reasons.

- Downstream mathematics needs sets over many element types at once
  (`Set X`, `Set Y`, `Set (X × Y)`, `Set (Set X)`). A generic version would
  carry a whole family of set types on every theorem.
- Over a fixed element type the contract has one model up to isomorphism.
  Sending a set to its membership predicate is injective by extensionality
  and surjective by comprehension. A generic version would have one instance.

The cost is one import direction: the file that defines the operations on
`Aim.Set` imports the typed construction, because a concrete type has to be
defined as something. The typed construction is the reference construction.

### Layout

```
Aim/SetTheory/
  SetInterface.lean     the contract
  Constructions/TypedSet/
    TypedSet.lean                 the type, ∈, Set.ext, set-builder, mem_setOf_iff
    Satisfies/SetInterface.lean   the certificate
  Constructions/ZFCSet/
    ZFCSet.lean                   in progress: the type, ∈, the first axioms
    Satisfies/SetInterface.lean   scaffold for its certificate
  Constructions/NBGSet/
    NBGSet.lean                   scaffold: the type and ∈, no axioms yet
    Satisfies/SetInterface.lean   scaffold for its certificate
  Constructions/TGSet/
    TGSet.lean                    scaffold: the type and ∈, no axioms yet
    Satisfies/SetInterface.lean   scaffold for its certificate
  OrderedPairInterface.lean   the ordered pair contract
  Constructions/LeanPair/
    LeanPair.lean                 Lean's (a, b) and its law
    Satisfies/OrderedPairInterface.lean   the certificate
  Constructions/KuratowskiPair/
    KuratowskiPair.lean           { {a}, {a, b} } and its law
    Satisfies/OrderedPairInterface.lean   the certificate
  Set.lean              ⊆ ∅ univ ∪ ∩ \ ∆ ᶜ, ⋃ and ⋂ over an index
                                  type, over a set of indices, and over a
                                  collection (⋃₀ ⋂₀), defined by set-builder
  Predicates.lean       Nonempty, Disjoint, Overlaps
  Class.lean            classes
  Collection.lean       sets of sets
  Family.lean           indexed families
  Powerset.lean         the power set 𝒫
  Pair.lean             the pair {a, b}
  Product.lean          the product of two sets ×ˢ
  Finite.lean           finite and infinite sets
  Theorems/                       Membership, Predicates, Subset, Algebra,
                                  Complement, Difference, SymmetricDifference,
                                  Indexed, IndexSets, Powerset, Pair,
                                  Product, Cover, Finite
```

### Rules

- **Other subjects import the interface files directly under `Aim/SetTheory/`, never `Constructions/`.**
- **Only `TypedSet.lean` may use the fact that a set is a predicate.** Every
  operation in `Set.lean` is defined by set-builder. The lemmas in
  `Theorems/Membership.lean` say what it means to belong to each operation;
  with `Set.ext` and `mem_setOf_iff` they are the contract for `Set`, and
  every later proof cites them.
- **Relations, functions and order are outside this folder.** They are
  separate developments that consume sets. Products and partitions are inside
  it: a product is a set of pairs, and a partition is a property of a
  collection.

## Class, Collection, Family

| Notion | Meaning | In Lean |
|---|---|---|
| Class | the things satisfying a predicate | `abbrev Class X := Set X` |
| Collection | an unindexed set of sets | `abbrev Collection X := Set (Set X)` |
| Family | an indexed assignment of sets | `def Family I X := I → Set X` |

`Class` and `Collection` are abbreviations, so every set operation and every
set theorem applies to them as stated. `Family` is a definition, because its
`⊆`, `∪` and `∩` are pointwise and so are new operations.

A class is what comprehension produces. Whether a class is a set depends on
the construction:

- **Typed construction.** Every class is a set.
- **ZFC.** A class is a property of sets. It is a set when some set has
  exactly its members. There is no set of all sets.
- **NBG.** The classes are the objects. A set is a class that is a member of
  some class.
- **TG.** As in ZFC: every object is a set and a class is a property of sets.
  Tarski's axiom puts every set inside a universe, which is itself a set.

`Class.extension`, `Class.IsRepresented` and `Class.IsProper` state this for
a universe `V` with membership between its own elements. They have no content
for an ordinary type `X`.

There is no `Universe` type. In the typed construction the universe of a set
is its element type `X`, with `Set.univ` as its set form. Following Enderton,
a universe in ZFC is always relative to a containing set.

### Finding a lemma in the editor

These imports give access to all four namespaces, including the laws for
unions and intersections of ranges.

```lean
import Aim.SetTheory.Class
import Aim.SetTheory.Theorems.Indexed

open Aim
```

Type a prefix such as `Collection.mem_` and press Ctrl+Space. The type of
the member tells you which operation you are using.

| Name | Membership test | Condition |
|---|---|---|
| `Set.mem_union_iff` | `x ∈ S ∪ T` | `x ∈ S ∨ x ∈ T` |
| `Class.mem_union_iff` | `x ∈ C ∪ D` | `x ∈ C ∨ x ∈ D` |
| `Collection.mem_union_iff` | `S ∈ C ∪ D` | `S ∈ C ∨ S ∈ D` |
| `Collection.mem_unionAll_iff` | `x ∈ ⋃₀ C` | `∃ S, S ∈ C ∧ x ∈ S` |
| `Family.mem_union_iff` | `x ∈ (F ∪ G) i` | `x ∈ F i ∨ x ∈ G i` |
| `Family.mem_unionAll_iff` | `x ∈ (⋃ i, F i)` | `∃ i, x ∈ F i` |

The common laws cite the original `Set` theorems. The family versions apply
them at each index. Any learner proof holes in the originals still apply.
Specialized names include `Class.mem_extension_iff`, `Collection.interAll_pair`
and `Family.unionAll_range`. For `f : J → I`, `F.reindex f` selects `F (f j)`
at index `j`. The map can skip sets, so its range can be smaller.

For a goal containing `⋃₀ (Family.range F)`, use `rw [Family.unionAll_range]`.
For the same expression written as `F.range.unionAll`, expand the abbreviation
first with `rw [Collection.unionAll, Family.unionAll_range]`. For the equality
`F.range.unionAll = F.unionAll` itself, `exact F.unionAll_range` works directly.

## Constructions

### Typed set (built)

A set of elements of `X` is a predicate on `X`. It certifies against
`SetInterface`.

It is shaped like Mathlib's `Set`. Lean's core library has no set type, so
that agreement can only be stated against Mathlib, and it lives in the
separate package `validation/mathlib`. Today that file proves the two round
trips only; the full comparison is SET-003.

### Ordered pairs (built)

The ordered pair has a contract of its own, `OrderedPairInterface`: a
pairing with one law, that two pairs are equal exactly when their first
terms are equal and their second terms are equal. Two constructions
certify against it.

- `LeanPair` is Lean's `(a, b)` of the type `X × Y`. It is core Lean, not
  Mathlib, so its certificate is in the project, as the certificates of
  `LeanNat` and `LeanEquality` are. Its terms may have different types. It
  is the ordered pair that the product of two sets and relations use.
- `KuratowskiPair` is the collection `{ {a}, {a, b} }`. Both terms have one
  type. It belongs with the axiomatic set theories, where every object is a
  set; the ZFC construction gets its own Kuratowski pair and certificate
  when SET-002 starts.

Other subjects write `(a, b)` directly and never assume the contract, in
the same way that they use `Aim.Set` and never assume `SetInterface`. The
contract does not say that every element of the pair type is a pair; that
property is not stated yet.

### ZFC, NBG and TG (later)

The folder `Constructions/ZFCSet/` holds the ZFC development, started on
17 December 2026: `ZFCSet.lean` has the type of sets, membership and the
first axioms, and `Satisfies/SetInterface.lean` is a scaffold with no
declarations.

The folders `Constructions/NBGSet/` (von Neumann–Bernays–Gödel) and
`Constructions/TGSet/` (Tarski–Grothendieck: Zermelo–Fraenkel set theory
with Tarski's axiom that every set is a member of a universe) were added as
scaffolds on 21 December 2026, imported by the aggregator. Each
construction file declares its primitives, as `ZFCSet.lean` does: the type
of objects (`NBGSet`, `TGSet`), the relation `Mem`, and the instance that
gives `x ∈ A`. Neither states an axiom of its theory, and each
`Satisfies/SetInterface.lean` has no declarations. In `NBGSet` the objects
are classes; no predicate for "is a set" is declared yet. Not settled for TG: whether it restates the Zermelo–Fraenkel
axioms on its own type or is built on `ZFCSet`.

Each is a separate axiomatic development: primitives, axioms, theorems. Its
assumptions are set up in sections, so they stay local to its own files. It
never replaces `Aim.Set`; analysis stays on the typed set.

Each construction proves, as its own theorems, that its operations behave as
the set operations do. For example, that the ZFC union of two sets has
exactly the members of either is a theorem of ZFC, from Pairing and Union. No
theorem about `Aim.Set` is formalized a second time: the general theory stays
on `Aim.Set`, and a construction proves what its certificate needs.

How far the contract reaches was settled with the user on 21 December 2026
(working notes Q580 to Q593):

- **A type `X` of the contract corresponds to one set `A` of the
  construction,** not to the type of all its sets. For a ZFC set `A` the
  elements are the members of `A` and the sets are the subsets of `A`.

  | Contract | Typed set | ZFC |
  |---|---|---|
  | the space | a type `X` | a set `A` |
  | a set | `S : Set X` | `B ⊆ A` |
  | `univ` | all of `X` | `A` |
  | `Sᶜ` | the elements of `X` not in `S` | `A \ B` |
  | `{x \| p x}` | a predicate on `X` | `{x ∈ A \| p x}`, by Separation |

  So `univ` and `ᶜ` are relative to the space, as in Halmos, *Naive Set
  Theory*, section 5, and ZFC provides both. ZFC certifies against
  `SetInterface` once for each set `A`, as the typed set does once for
  each type `X`. `ZFCSet.lean` states Separation over Lean predicates, so
  the certificate has full comprehension. The instance compiled in a
  scratch file; it is not yet in `Satisfies/SetInterface.lean`.
- **A construction also owes a power space and a product space**
  (decided by the user on 21 December 2026, working notes Q595 and Q596;
  the form below is Claude's and is not confirmed). `SetInterface X S`
  covers what speaks of one space. A collection, `⋃₀`, `⋂₀`, `𝒫` and a
  cover speak of sets of sets, and a product speaks of sets of pairs. The
  form proposed: the construction certifies `SetInterface` again, with no
  new class.

  | Obligation | Certificate | Typed set | ZFC over `A` |
  |---|---|---|---|
  | the space | `SetInterface X S` | `Set X` | subsets of `A` |
  | power space | `SetInterface S C` | `Set (Set X)`, nothing to prove | sets whose members are subsets of `A`; Separation inside the power set of `A` |
  | product space | `OrderedPairInterface X Y P` and `SetInterface P R` | `X × Y` and `Set (X × Y)`, nothing to prove | Kuratowski pairs; not written |

  `𝒫`, `⋃₀` and `×ˢ` are then defined once from the certificates. A
  scratch file compiled the first two rows for both constructions and the
  third for the typed set. The ZFC product certificate needs the ordered
  pair theorem (Enderton, Theorem 3A) in ZFC, which `ZFCSet.lean` does not
  have. `⋃ i ∈ J` uses two unrelated spaces and adds no obligation.
- **The type `ZFCSet` as a whole is a different thing.** There an element
  of a set is a set, and it is where sets are built: pairs, `a ∪ {a}`,
  power sets. It has no universal set and no absolute complement
  (Enderton, Theorem 2A, p. 22), and no subject asks it for one. It is
  the universe of a first-order structure (`Language.Structure`), and its
  subsets are the classes of `Class.lean`.
- **Classes and universes are outside the contract.** A class is for
  speaking about the model. A universe is met in category theory, where
  Lean's levels serve. The axiom of universes belongs to TG as a theory.
- **If Separation is restated over first-order formulas** (LOGIC-001), it
  covers definable predicates only, the subsets of `A` embed into the
  typed sets without filling them, and this point reopens. NBG's
  predicative class comprehension has the same split.

Not settled: whether the set theorems are restated over the contract so
that both certificates are used (SET-008).

- **Transfer.** Lean transfers nothing automatically. A theorem wanted in a
  construction is restated there and proved through the certificate.

Indexed families in ZFC are functions, and functions are outside the set
layer, so that part of a ZFC certificate follows ZFC relations and functions.

## Not planned

Making order theory and analysis generic over the set type, as `lra-lean`
did. That put the set-interface assumptions on every theorem.
