# Set interfaces

Other subjects use `Aim.Set X`. The typed set is the default. A section can
select the bounded ZFC representation for types that have a ZFC encoding.
The common operations and laws use the selected certificate.

## How to use the switch

```lean
import Aim.SetTheory.SetTheoryAggregator

open Aim

example {X : Type} (S T : Set X) : S ∪ T = T ∪ S := by
  exact Set.union_comm S T

section
open scoped Aim.ZFCSet
variable (A : ZFCSet)

example (S T : Set (ZFCSet.Members A)) : S ∪ T = T ∪ S := by
  exact Set.union_comm S T

end
```

Lean chooses the model when it elaborates a declaration. Closing the section
restores the previous defaults. A declaration already specialized to the
typed set keeps that meaning. To write a reusable theorem, introduce
`variable {X : Type u} [SetModel X]` before its statement. Introduce the
additional models below when the statement uses other spaces.

Ordinary consumers import the particular public files directly under
`Aim/SetTheory/`. The aggregator above makes all the optional constructions
available for the example. Importing the aggregator alone leaves the typed
default in effect. See [the switch tests](../tests/SetModel.lean).

## Contract, selection and public API

| File under `Aim/SetTheory/` | Responsibility |
|---|---|
| [SetInterface.lean](../Aim/SetTheory/SetInterface.lean) | Given membership on a carrier, provide comprehension, its membership law and extensionality. |
| [SetModel.lean](../Aim/SetTheory/SetModel.lean) | Select a carrier in the element type's universe, membership and its certificate. |
| [Set.lean](../Aim/SetTheory/Set.lean) | Define `Set X`, `setOf`, notation, instances, operations, `Set.ext` and `Set.mem_setOf_iff`. |
| [Theorems/Membership.lean](../Aim/SetTheory/Theorems/Membership.lean) | Derive membership laws from comprehension. Inclusion is defined directly by membership. |
| [Theorems/Algebra.lean](../Aim/SetTheory/Theorems/Algebra.lean) | Prove set algebra once using the public laws. |

### Rules

Each construction owns its certificate under `Constructions/<Name>/Satisfies/`.
The public `Set` module imports the typed certificate for the low-priority
default. It does not import ZFC. Only `Constructions/TypedSet/TypedSet.lean`
uses the representation of a typed set as a predicate. Consumers use
set-builder and the membership lemmas. A proof that relies on reducing
membership in the empty set to `False`, for example, should cite
`Set.notMem_empty` instead.

## Which models a declaration needs

| Surface | Additional assumptions beyond `[SetModel X]` |
|---|---|
| Subset, empty, universal, insert, singleton, unordered pair, algebra, predicates and finiteness | None |
| `Class X`, `Family I X`, reindexing, `⋃ i, F i` and `⋂ i, F i` | None |
| Bounded union and intersection over `J : Set I` | `[SetModel I]` |
| `Collection X`, ranges, covers, power sets, `⋃₀` and `⋂₀` | `[SetModel (Set X)]` |
| Power set of a power set | Also `[SetModel (Set (Set X))]` |
| `S ×ˢ T` for `T : Set Y` | `[SetModel Y] [SetModel (X × Y)]` |

A model for one element type does not determine models for arbitrary other
types. The typed default can fill any missing selection. When adding a
construction, check the selected carrier by definitional equality for the
base, power and product spaces. A theorem that works for every model cannot
by itself detect accidental fallback.

## Consumers of the selected model

Declare the models when defining a generic consumer. Lean resolves omitted
instances when checking a declaration. Opening a scope later cannot change
the selection inside a previously checked definition.

* [Relations and graphs](relations-functions-maps.md#level-1-relations)
  use the selected product model. Factor models enter when an operation
  takes or returns a set on a factor.
* Bounds, chains, intervals and the inclusion order on `Set X` use
  `[SetModel X]`. Bounds on collections, closure systems and generated
  sets also use `[SetModel (Set X)]`.
* [Order completeness](../Aim/OrderTheory/Bounds/Completeness.lean)
  quantifies over the selected sets. [CompleteOrderedField](../Aim/Algebra/Structures/Field.lean)
  takes the same model parameter so its completeness law applies to those sets.
  Generic callers must put `[SetModel F]` before `[CompleteOrderedField F]`,
  including callers that only use coordinates such as `R2 F`.
* [Generated sets along a relation](../Aim/Induction/GeneratedFrom.lean)
  and [Peano triples](../Aim/PeanoSystem/Interface/IsPeanoSystem.lean)
  use models on `X`, `X × X` and `Set X`. Induction on membership in an
  arbitrary set of natural numbers needs only the model on the numbers.
* A topology is a collection. Both `TopologicalSpace X` and
  `MetricSpace X R` use models on `X` and `Set X`. Sets of distances also
  use the model on `R`. The underlying distance laws in `Metric X R` are
  independent of the selection.
* A line in a coordinate plane uses the model on `Vector F 2`. Its
  translation also uses the product model for the graph of the translation.
  When the points already have a known type, use `Metric.toMetricSpace`
  on the metric directly. For a bundled space `M`, the corresponding
  selection is on `M.carrier`. Lean can choose the typed default for that
  projection even when the underlying vector type has a local model.

The [consumer tests](../tests/SetModelConsumers.lean) exercise abstract and
scoped selections. After a build, `lake env lean scripts/CheckSetModels.lean`
checks compiled declaration types and bodies in the import graph of `Aim`
for direct references to `TypedSet` or its namespace. CI runs both checks.
The typed construction supplies the default. The only consumer exception is
[`MetaSet`](../Aim/MetaLanguage/Set.lean), whose metalanguage semantics must
remain independent of the object theory.

## Class, Collection, Family

`Class X` abbreviates `Set X` and `Collection X` abbreviates `Set (Set X)`.
`Family I X` is an assignment `I → Set X` with pointwise operations. These
families use Lean functions. Their use does not assert that every Lean
function is a function object of the foundational theory.

`Class.extension`, `Class.IsRepresented` and `Class.IsProper` additionally
use membership between objects of the same type. In particular,
`Class ZFCSet` describes an external predicate on the whole domain.
`Set (ZFCSet.Members A)` in the ZFC scope describes a subset of one set.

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

### Typed set

[TypedSet](../Aim/SetTheory/Constructions/TypedSet/TypedSet.lean) supplies the
predicate representation. Its [certificate](../Aim/SetTheory/Constructions/TypedSet/Satisfies/SetInterface.lean)
installs the default selector. [Validation](../validation/mathlib/AimMathlibValidation/Set.lean)
checks the round trips, membership, inclusion, basic operations and the
indexed, bounded and collection unions and intersections against Mathlib.
It checks correspondence of operations. The project retains its own lemma
names and imports no Mathlib in the core.

### Ordered pairs

[OrderedPairInterface](../Aim/SetTheory/OrderedPairInterface.lean) requires
that equality of encoded pairs is equivalent to equality of both components.
It does not require every object of the target type to be a pair. Lean pairs
and the collection-valued Kuratowski construction have their own certificates
and learner exercises. The ZFC encoding below has its own proof on ZFC objects.

### ZFC, NBG and TG (later)

The [ZFC certificate](../Aim/SetTheory/Constructions/ZFCSet/Satisfies/SetInterface.lean)
uses `ZFCSet.Space X` to give a bijection between a Lean type and the members
of an ambient set. This lets the same subset construction handle nested
power spaces and products. The ZFC axioms are currently declared over
`ZFCSet : Type`, so these encodings live in that universe.

| Type in the ZFC scope | Interpretation |
|---|---|
| `ZFCSet.Members A` | The members of A |
| `Set (ZFCSet.Members A)` | ZFC subsets of A |
| `Set.univ` and `Sᶜ` on that space | A and the complement of S relative to A |
| `Collection (ZFCSet.Members A)` | Subsets of the power set of A |
| `Set (ZFCSet.Members A × ZFCSet.Members B)` | Subsets of the Cartesian product of A and B |

The [ordered-pair certificate](../Aim/SetTheory/Constructions/ZFCSet/Satisfies/OrderedPairInterface.lean)
encodes a pair by {{a}, {a, b}}. Separation inside the double power set of
the union of A and B yields the set of these codes. The public type still
uses Lean pairs, so projections and notation work unchanged. The scoped
instance applies only where `ZFCSet.Space` is available. Unrelated types
and the domain `ZFCSet` itself keep the typed default.

The certificate uses the axioms already available in the ZFC construction.
It establishes the bounded interface, without claiming a completed ZFC
development or the existence of a model of ZFC. NBG and TG remain
scaffolds under SET-002. TG's axiom of universes belongs to that theory.
NBG will need to account for its distinction between sets and classes.

## Model theory follow-up

`SetModel` currently selects a certified representation. Once formal
satisfaction for the language of set theory is available, revisit how to
connect this selection to a structure satisfying the theory (SET-009).
In particular, current Separation accepts arbitrary Lean predicates.
First-order Separation covers definable predicates, so a first-order model
alone would not justify the present comprehension field for every Lean
predicate. Keep the satisfaction statement and this additional obligation
explicit when the connection is designed.
