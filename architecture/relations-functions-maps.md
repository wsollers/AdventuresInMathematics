# Relations, Functions, Operations, and Maps

This is the design for SET-001 and SET-006. The current
[function interface](../Aim/Relations/Functions/Interface/Function.lean)
retains ordinary Lean arrows and adds a certified `Function A B`.
[Mapping](../Aim/Relations/Mappings/Interface/Mapping.lean) is an abbreviation
for that type. The [conversion table](#level-3-maps) records the implemented
interface. Older planning sections below use `Map` for this role.

The core definitions below were typechecked against `Aim.Set` in a scratch
file on 29 November 2026, as were a representative operation law of each
kind and its bridge to the mixins now in `Aim/Algebra/Laws/Operation.lean`, and the
definitions of products, partitions, refinement, classes and the quotient
map. No Lean file was added to the project then.

Implementation started on 1 December 2026, in the order of Feferman §2.3.
Written so far: `Set.prod` with `×ˢ` in
`Aim/SetTheory/Product.lean`, and the type `Relation` with
`domain` and `range` in `Aim/Relations/Relation/Interface/Relation.lean`. Their
statements started as learner exercises in the two `Theorems` files.

Added on 11 December 2026, on the user's instruction: `Relation.image` and
`Relation.preimage` in the same interface file, and `range`, `image` and
`preimage` of a function in `Aim/Relations/Functions/Interface/Function.lean`, each
the relation's definition applied to `graph f`. The relation membership
lemmas are proved in `Aim/Relations/Relation/Theorems/Relation.lean`. The function
exercises remain in `Aim/Relations/Functions/Theorems/Image.lean`. The set argument is named `A` for a
set of inputs and `B` for a set of outputs, as in the theorem files; the
tables below write `S` and `T` for the same arguments.

Also written before that date: the inverse, `SingleValued`, `Total`,
`TotalOn` and `graph`. Binary operations also expose their graphs. See
[Interface, contract and certificates](#interface-contract-and-certificates)
for why the folder has no contract class and no `Constructions` folder.

## Requirements

1. Ordinary work stays in native Lean: `f : X → Y`, `f x`, `g ∘ f`, `fun`.
2. Anything a textbook asks about a function can be obtained from it when
   needed: its domain, codomain, graph, range, images, preimages, fibers,
   inverses, and whether it is injective, surjective or bijective.
3. A function can be restricted to a smaller domain, given a different
   codomain, and extended to a larger domain.
4. The set operations apply: union, intersection, difference and inclusion
   of functions, read as operations on their graphs.
5. One name means one thing. `Surjective`, `image` and `comp` do not acquire
   a second, incompatible meaning at another level.
6. A value outside the domain never affects a statement about a map.
7. Classical choice appears only where it is mathematically required, and
   each such place is marked.

## The design on one page

The first two levels also represent relations with missing or multiple outputs.

| Level | Lean type | What it knows | Use it when |
| --- | --- | --- | --- |
| Relation | `Relation X Y` | its pairs; domain and range are computed from them | reasoning about graphs, set operations, inverses |
| Correspondence | `Correspondence X Y` | a graph together with its declared source and target | comparing triples and testing totality and surjectivity |
| Bare function | `X → Y` | its rule; domain and codomain are the whole types | the types already say where it is defined |
| Function or mapping | `Function A B`, also `Mapping A B` | graph, declared endpoints, evaluator and certificates | working with a specified source and target |

A Lean function has a graph, and `Function.ofLean` preserves this graph and
the original executable rule. `Function.ofGraph` accepts a graph and its
function certificate. It recovers the unique value by classical choice.
`Function.ofCertified` accepts a supplied evaluator and a proof of agreement.

Two rules make the three levels one API.

- **Same name at every level.** `graph`, `range`, `image`, `preimage`,
  `fiber`, `Injective`, `Surjective`, `Bijective`, `comp` and `restrict`
  exist at each level where they make sense. The table under
  [One vocabulary](#one-vocabulary) lists them.
- **One definition for every name.** Settled on 3 December 2026; it
  replaces the earlier rule, "a bridge theorem for every name", under which
  each concept was defined separately at each level. A concept is defined
  once, on relations: as a set built from the pairs, or as a property of the
  pairs. The name for a bare function is that definition applied to its
  graph, so `range f` is `(graph f).range` and `Injective f` is
  `(graph f).Injective`. One theorem then gives the form a textbook writes
  for a function, `y ∈ range f ↔ ∃ x, f x = y`, and proofs cite that
  theorem and do not unfold the definition, following the
  `cite-do-not-unfold` rule. The name for a map is the same definition
  applied to `φ.graph`.

  The reason is that the project should hold one concept of range, of image
  and of injectivity, not three that are proved equal. In set theory a
  function is a relation that is total and single-valued, and its range is
  the range of that relation. Lean's function is a rule and not a set of
  pairs, which is why `graph` exists: it is the one conversion from the rule
  to the pairs. `graph_total`, `graph_singleValued` and
  `Relation.exists_graph_eq` say that the rule and the pairs carry the same
  information.

  Two things are not defined through the graph, because they are Lean's own:
  composition `g ∘ f` and `id`. Their agreement with `Q.comp R` and
  `Relation.id` stays a theorem.

A shared name means a shared meaning, not always a shared formula. A law
can need different hypotheses at different levels. An arbitrary relation
obeys fewer image and preimage laws than a function does, and a map's
preimages lie inside its domain, so a complement is taken relative to that
domain. Where a law changes, each version is stated separately under
[Laws to state](#laws-to-state).

A mapping has exactly the same fields as a function. Its evaluator between
member types is available through `f.toSubtype`.

## What is taken from Lean

Function types, application, `fun`, composition `g ∘ f` and `id` are Lean's
own. So are ordered pairs `X × Y`, the subtype `{x : X // x ∈ A}` and `∃`.
The ordered pair has a contract, `OrderedPairInterface`, and Lean's `(a, b)`
is certified against it as the construction `LeanPair`. The Kuratowski pair
`{ {a}, {a, b} }` is a second construction; it needs both terms in one type,
so relations do not use it. The layout is in `architecture/set-interfaces.md`.
These are core Lean, not Mathlib. Redefining them would give up native use,
which is the first requirement.

Everything named in this document is project-owned, including `Injective`,
`Surjective`, `image` and `preimage`. Lean's `Function.Injective` and
Mathlib's `Set.image` are not used; agreement with them belongs to the
separate `validation/mathlib` package.

## Interface, contract and certificates

`Aim/Relations/Relation` has an `Interface` folder for its definitions and a
`Theorems` folder for its laws, as `Aim/PeanoSystem` does. It has no
contract class, no `Constructions` folder and no `Satisfies` file.

- **No contract.** A contract states what every construction must supply.
  For sets that is membership, extensionality and comprehension. A relation
  is the set `Set (X × Y)`, so those three are already supplied by the set
  contract at the type `X × Y`. A relation adds no primitive of its own.
- **Lean has no relation type to certify against.** Lean core writes a
  relation as a two-place predicate, `X → Y → Prop`. For a relation on one
  type it supplies `Equivalence`, `Setoid`, `Subrelation`, `InvImage`,
  `Relation.TransGen`, `WellFounded` and the classes `Std.Refl`,
  `Std.Antisymm`, `Std.Total` and `Std.Irrefl`. It has no domain, range,
  inverse, composition or single-valuedness. Checked against the
  toolchain sources for Lean 4.32.1 on 1 December 2026.
- **The certificate is the bridge to the predicate form.**
  The round trips for `Relation.ofPredicate` and `Relation.toPredicate`,
  specified under [Level 1](#level-1-relations), express that a relation
  and a two-place predicate in Lean carry the same information. When the
  laws of a relation on one set are written, each gets a statement that it
  agrees with Lean's form, for example `Equivalence` for the predicate of
  an equivalence on the whole type.
- **Mathlib.** Agreement with Mathlib's relations belongs to the separate
  `validation/mathlib` package, as SET-003 does for sets.

Lean core's namespace `Relation` and the project's `Aim.Relation` do not
collide: inside `namespace Aim`, `Relation.TransGen` still resolves to
core.

## Prerequisites in set theory

These are needed before the first relation is written.

- **Product of sets.** `Set.prod A B : Set (X × Y)` with notation `A ×ˢ B`,
  and its membership lemma. `×` is already the product of types. The
  indexed product is specified under [Products](#products) and is not needed
  for the first relation.
- **Pair binders.** Set-builder notation accepts `{x | p x}`,
  `{x : X | p x}` and `{x ∈ A | p x}` only. Either add `{(x, y) | p x y}` or write graphs with
  `p.1` and `p.2`. The definitions below use `p.1` and `p.2`.

`Disjoint`, `Overlaps` and `Nonempty` are predicates on sets, not relations
in the sense of this design. They are in
`Aim/SetTheory/Predicates.lean`, so that "relation" has one meaning
in the project. The file was renamed from `Relations.lean` on 29 November
2026.

## Level 1: relations

```lean
abbrev Graph (X : Type u) (Y : Type v) [SetModel (X × Y)] :=
  Set (X × Y)

abbrev Relation (X : Type u) (Y : Type v) [SetModel (X × Y)] :=
  Graph X Y
```

The graph records the pairs. Reading membership as relatedness gives the
relation. For addition on `N`, the graph contains `((a, b), a + b)`. For
multiplication it contains `((a, b), a * b)`. Both have type `Graph (N × N) N`.
Graphs of arbitrary finite arity are deferred under REL-002.

The product model suffices for `graph f`, `Total` and `SingleValued`.
`domain` and `TotalOn` additionally use `[SetModel X]`, and `range` uses
`[SetModel Y]`. Images and preimages use both factor models. The inverse
uses the reversed product model `[SetModel (Y × X)]`. A binary operation's
graph uses `[SetModel ((X × X) × X)]`.

The [consumer tests](../tests/SetModelConsumers.lean) check that
`open scoped Aim.ZFCSet` selects ZFC subsets for relations between two
member types. The rule `f : X → Y` remains a Lean function throughout.

`Relation` is an abbreviation, as `Collection` and `Class` are. The reason
is requirement 4: because Lean sees
through the abbreviation, `R ∪ Q`, `R ∩ Q`, `R \ Q`, `Rᶜ`, `R ⊆ Q`, `∅`,
indexed unions and every set theorem already proved apply to relations with
nothing restated. `R.domain` still resolves to `Relation.domain`.

The [graph interface](../Aim/Relations/Graph/Interface/Graph.lean) uses
`Graph.ofPredicate` and `Graph.toPredicate` for predicates of type
`X × Y → Prop`. The [relation interface](../Aim/Relations/Relation/Interface/Relation.lean)
uncurries a binary predicate `P : X → Y → Prop` before passing it to
`Graph.ofPredicate`. In the other direction, `R.toPredicate` curries
`Graph.toPredicate R`. The [conversion checks](../validation/lean/RelationConversions.lean)
exercise both forms under the typed and ZFC models. The
[theorem exercises](../Aim/Relations/Relation/Theorems/Relation.lean)
state both round trips and the correspondence between inclusion and
pointwise implication, union and disjunction, intersection and conjunction.
Order theory can keep using `≤` as a predicate.

### Views and operations

| Name | Meaning |
| --- | --- |
| `R.domain` | the `x` with some `(x, y) ∈ R` |
| `R.range` | the `y` with some `(x, y) ∈ R` |
| `R.image S` | the `y` related to some `x ∈ S` |
| `R.preimage T` | the `x` related to some `y ∈ T` |
| `R.sectionAt x` | the `y` with `(x, y) ∈ R` |
| `R.fiber y` | the `x` with `(x, y) ∈ R` |
| `R.inverse` | the graph obtained by applying product symmetry to each pair |

**Words and names (decided by the user, 9 December 2026).** The project
says "codomain" and "image". The codomain is the declared target, `Y` in
`Relation X Y` or `B` in `Map A B`; it is never called the range. The set
of all second terms is "the image" in prose and `R.range` in Lean. The
name `image` is kept for `R.image S`, which takes a set, so the two are
linked by one theorem, `R.range = R.image Set.univ`. Mathlib makes the
same split for functions (`Set.range f`, `Set.image f s`). Its relation
name `cod` for the set of second terms is not copied.
| `Q.comp R` | `R` first, then `Q`: `(x, z)` with `(x, y) ∈ R` and `(y, z) ∈ Q` for some `y` |
| `Relation.id A` | the pairs `(x, x)` with `x ∈ A` |
| `R.restrictDomain A` | the pairs of `R` with first entry in `A` |
| `R.restrictRange B` | the pairs of `R` with second entry in `B` |
| `R.restrictTo A` | for `R : Relation X X`, the pairs with both entries in `A`: `R ∩ (A ×ˢ A)` |

`Q.comp R` applies `R` first so that it reads like `g ∘ f`, and
`graph (g ∘ f) = (graph g).comp (graph f)` holds without a swap.

The direct set-builder definitions keep model requirements local to each
operation. The [graph interface](../Aim/Relations/Graph/Interface/Graph.lean)
also exposes the following constructions as abbreviations. The
[comparison theorems](../Aim/Relations/Graph/Theorems/Graph/Image.lean) state
their right-hand sides explicitly.

| Direct | Derived |
| --- | --- |
| `G.image A` | `G.imageViaProjection A` |
| `G.preimage B` | `G.preimageViaInverse B`, `G.preimageViaProjection B` |
| `G.sectionAt x` | `G.sectionAtViaImage x` |
| `G.fiber y` | `G.fiberViaPreimage y`, `G.fiberViaInverse y` |

`R.preimage T` is the existential preimage: the `x` with *some* output in
`T`. For an arbitrary relation it does not obey every law of a function's
preimage. It preserves unions. It preserves intersections only up to
inclusion, and it does not preserve complements. The stronger laws return
when the relation is single-valued or a function graph, and are stated with
those hypotheses.

### Properties

Four properties are named separately. They come in two dual pairs.

| Name | Meaning | Dual |
| --- | --- | --- |
| `R.TotalOn A` | every `x ∈ A` has at least one output | `R.SurjectiveOn B` |
| `R.SingleValued` | no `x` has two outputs | `R.Injective` |
| `R.SurjectiveOn B` | every `y ∈ B` is an output | `R.TotalOn A` |
| `R.Injective` | no `y` is the output of two inputs | `R.SingleValued` |

The duality is two theorems: `R.Injective ↔ R.inverse.SingleValued` and
`R.SurjectiveOn B ↔ R.inverse.TotalOn B`. Single-valuedness is not stated
relative to a set; only totality needs one.

The [graph interface](../Aim/Relations/Graph/Interface/FunctionGraph.lean)
defines these predicates. A relation is a graph, so `R.Total` is
`Graph.Total R`, with no second definition. `R.Total` quantifies over all of `X` and
`R.Surjective` over all of `Y`. Both use only the set model on `X × Y`.

### Function graphs

```lean
def Graph.IsFunctionGraph [SetModel X] [SetModel Y] (G : Graph X Y)
    (A : Set X) (B : Set Y) : Prop :=
  G ⊆ A ×ˢ B ∧ G.TotalOn A ∧ G.SingleValued
```

An equivalent form is a theorem:
`R.IsFunctionGraph A B ↔ R.domain = A ∧ R.range ⊆ B ∧ R.SingleValued`.
A graph determines its domain and its range. It does not determine a
codomain: any `B` containing the range will do.

`R.Bijective` means that each element has exactly one partner in each
direction over the whole types `X` and `Y`. It groups the four conditions
as `(R.Total ∧ R.SingleValued) ∧ (R.Surjective ∧ R.Injective)`.
For example, the inverse of addition on natural numbers is injective
and surjective, yet 5 has several decompositions.

For a chosen source `A` and target `B`, `R.BijectiveOn A B` means
`R.IsFunctionGraph A B ∧ R.SurjectiveOn B ∧ R.Injective`. Equivalently,
`R` is a function graph from `A` to `B` and its inverse is a function
graph from `B` to `A`.

For **every** graph, `R.preimage = R.inverse.image`. When `R.BijectiveOn A B`,
image and preimage undo each other on subsets of `A` and `B`, respectively.
The [function graph exercises](../Aim/Relations/Graph/Theorems/FunctionGraph.lean)
distinguish these round trips from the existence of an inverse graph.

A single-valued relation with no sets attached is the textbook "function as
a set of pairs", with domain `R.domain`. It is the right form for a function
whose domain is not known in advance, such as a member of the set of all
partial functions from `X` to `Y`. No fourth type is introduced for this.

### Correspondences

Bourbaki's [correspondence](../Aim/Relations/Correspondence/Interface/Correspondence.lean)
is the triple `(G, A, B)`. In Lean, `Γ(G, A, B) h` packages the triple with
`h : G ⊆ A ×ˢ B`. The containment proof contributes no additional equality
condition. Two triples with the same graph can have different sources or
targets. Totality refers to the source and surjectivity to the target.
The [validation examples](../validation/lean/Correspondence.lean) vary just
the target of a singleton graph.

The inverse has triple `(G.inverse, B, A)`, even when an output has many
inputs. The identity on `A` has triple `(Graph.diagonal A, A, A)`.
`Ψ.comp Γ h` requires `h : Γ.target = Ψ.source`.
See Bourbaki, *Theory of Sets*, II, §3, nos. 1–3, pp. 76–80.

### Relations on one set

The [properties](../Aim/Relations/Relation/Interface/Properties.lean) of a
relation `R : Relation X X` have separate [algebraic characterizations and
implications](../Aim/Relations/Relation/Theorems/Properties.lean).
`architecture/identity-and-equality.md` leaves them here and records one open
question: whether equivalence and congruence are also stated there for a bare
relation `X → X → Prop`. Write `a ~ b` for
`(a, b) ∈ R`.

| Name | Statement |
| --- | --- |
| `R.ReflexiveOn A` | `a ~ a` for every `a ∈ A` |
| `R.Irreflexive` | never `a ~ a` |
| `R.Symmetric` | `a ~ b → b ~ a` |
| `R.Antisymmetric` | `a ~ b → b ~ a → a = b` |
| `R.Asymmetric` | `a ~ b → ¬ b ~ a` |
| `R.Transitive` | `a ~ b → b ~ c → a ~ c` |
| `R.ConnectedOn A` | `a ~ b` or `b ~ a` for distinct `a b ∈ A` |
| `R.ConnexOn A` | `a ~ b` or `b ~ a` for all `a b ∈ A` |
| `R.RightEuclidean` | `a ~ b → a ~ c → b ~ c` |
| `R.LeftEuclidean` | `b ~ a → c ~ a → b ~ c` |
| `R.IsToleranceOn A` | `R ⊆ A ×ˢ A`, reflexive on `A`, symmetric |
| `R.IsPartialEquivalenceOn A` | `R ⊆ A ×ˢ A`, symmetric, transitive |
| `R.IsEquivalenceOn A` | `R ⊆ A ×ˢ A`, reflexive on `A`, symmetric, transitive |
| `R.IsPreorderOn A` | `R ⊆ A ×ˢ A`, reflexive on `A`, transitive |
| `R.IsPartialOrderOn A` | a preorder on `A` that is antisymmetric |
| `R.IsStrictPartialOrderOn A` | `R ⊆ A ×ˢ A`, irreflexive, transitive |
| `R.IsTotalPreorderOn A` | a preorder on `A` that is connex on `A` |
| `R.IsTotalOrderOn A` | a partial order on `A` that is connex on `A` |
| `R.IsStrictTotalOrderOn A` | a strict partial order on `A` that is connected on `A` |

Reflexivity and both comparability laws specify which pairs must exist on
`A`. The other elementary laws constrain the pairs already present.
`StronglyConnectedOn` abbreviates `ConnexOn`. Tarski’s connectedness in
§29 excludes equal arguments. Adding reflexivity gives connexity.
The field `R.field` is `R.domain ∪ R.range`. A symmetric transitive relation
is an equivalence on this set even if some elements of `A` never occur.

An equivalence on `A` is contained in `A ×ˢ A`, in the same way that a
function graph is contained in `A ×ˢ B`. Without that boundary a relation
could be reflexive on `A`, symmetric and transitive and still relate a point
of `A` to a point outside it, and the class `R.image {a}` would leave `A`.
With it, every class is a subset of `A` and the classes of the elements of
`A` cover `A`. A larger relation is cut down first, as `R.restrictTo A`.
All the combined predicates carry the same boundary.

The relation laws have sides as well. `TotalOn` and `SurjectiveOn` are the
left and right forms of "every element is related to something";
`SingleValued` and `Injective` are the right and left forms of uniqueness;
the two Euclidean laws are a left and right pair. The inverse turns each
into its partner.

Order theory calls `ConnexOn` "total" (`IsLETotal`). The word is not reused
here because `TotalOn` already means that every input has an output.

The order classes are not rewritten. Each is a relation law for `≤` through
`Relation.ofPredicate`, for example `IsLETrans X` is `Transitive` for
`Relation.ofPredicate (· ≤ ·)`.

Equivalence classes are images, with the class of `a` equal to
`R.image {a}`. Classes and their correspondence with partitions are
specified under [Partitions](#partitions).

### Relations as elements and operands

For sets `A : Set X` and `B : Set Y`, [`Relation.between A B`](../Aim/Relations/Relation/Interface/RelationsOnRelations.lean)
is `𝒫 (A ×ˢ B)`. Its type is `Set (Relation X Y)`. A comparison such as
`Relation.inclusion X Y` is a relation on the whole type of relations.
Its pairs are themselves pairs of relations. The same construction compares
domains, ranges and, for relations on one type, symmetric closures.

The [concrete algebra tuples](../Aim/Relations/Relation/Interface/RelationAlgebra.lean)
use all of `Relation X X`. This choice fixes the universal relation and
the complement relative to `X × X`. For a proper subset `A`, the complement
relative to `A ×ˢ A` would instead be `(A ×ˢ A) \ R`. The
[law statements](../Aim/Relations/Relation/Theorems/RelationAlgebra.lean)
use the existing graph composition and inverse, with no global algebra
instances on sets.

### Standard relations

Some relations come with every set. They are defined once and named, so a
statement can refer to them and the relation laws can be stated of them.

| Name | Type | Pairs | Laws it satisfies |
| --- | --- | --- | --- |
| `∅` | `Relation X Y` | none | the smallest relation |
| `A ×ˢ B` | `Relation X Y` | every `(x, y)` with `x ∈ A`, `y ∈ B` | the largest relation from `A` to `B` |
| `Relation.id A` | `Relation X X` | `(x, x)` for `x ∈ A` | the smallest equivalence on `A` |
| `A ×ˢ A` | `Relation X X` | every pair in `A` | the largest equivalence on `A` |
| `Relation.mem X` | `Relation X (Set X)` | `(x, S)` with `x ∈ S` | |
| `Relation.subset X` | `Relation (Set X) (Set X)` | `(S, T)` with `S ⊆ T` | a partial order |
| `Relation.disjoint X` | `Relation (Set X) (Set X)` | `(S, T)` with `S`, `T` disjoint | symmetric |
| `kernel f` | `Relation X X` | `(a, b)` with `f a = f b` | an equivalence |
| `C.toRelation` | `Relation X X` | `(a, b)` lying in one member of `C` | an equivalence on `A` when `C` partitions `A` |
| `Collection.refinement X` | `Relation (Collection X) (Collection X)` | `(C, D)` with `C` refining `D` | a preorder; a partial order on the partitions of one set |

The **diagonal relation** Δ_A is the identity relation `Relation.id A`
(REL-001). A pair `(x, y)` lies on the diagonal exactly when `x ∈ A` and
`x = y`. For the [fiber product](#products), the two images must form a
pair on the diagonal of their common codomain.

The Cartesian product is the universal relation. "`R` is a relation from `A`
to `B`" is the statement `R ⊆ A ×ˢ B`, and it holds exactly when
`R.domain ⊆ A` and `R.range ⊆ B`. A function graph and an equivalence are
both bounded this way.

`mem`, `subset`, `disjoint` and `refinement` are `Relation.ofPredicate` applied
to the predicate already in use. The predicate stays the working form;
the relation is there when a statement is about the relation itself.

## Level 2: bare functions

Nothing is wrapped. For `f : X → Y` the following are available directly.
Each name is the relation's definition applied to `graph f`, with one
theorem that states it in terms of `f x`
(see [The design on one page](#the-design-on-one-page)).

### Views

| Name | Meaning |
| --- | --- |
| `graph f` | the pairs `(x, f x)`, a `Relation X Y` |
| `range f` | the values `f x` |
| `image f S` | the values `f x` for `x ∈ S` |
| `preimage f T` | the `x` with `f x ∈ T` |
| `fiber f y` | the `x` with `f x = y` |

The domain and codomain of a bare function are `Set.univ`. There is nothing
to look up: the types say it.

### Using a Lean function as a relation

`graph f` is the conversion, and it is the only one. Three things then let
a Lean function be used wherever the project's theory of relations applies.

- **The relation.** `graph f : Relation X Y`. Inside a proof, name it with
  `let R := graph f`. `have R := graph f` forgets what `R` is, and
  `graph_total f` no longer has the type `R.Total`.
- **Its two properties.** `graph_total f` and `graph_singleValued f`. A
  theorem about total single-valued relations applies to `graph f` by citing
  them.
- **Rewriting between the two forms.** `rw [mem_graph_iff]` turns
  `(x, y) ∈ graph f` into `y = f x`, and `rw [← mem_graph_iff]` turns it
  back.

Two shorter spellings were tried in a scratch file on 3 December 2026. They
are recorded here and are not written.

- A coercion, `instance : Coe (X → Y) (Relation X Y) := ⟨graph⟩`. It works
  where a relation is expected: `(f : Relation X Y).domain`,
  `(f : Relation X Y) ∪ g`, `R ⊆ f`. It fails where nothing says a relation
  is wanted: `(x, y) ∈ f` and `Relation.domain f`. Lean replaces the
  coercion by `graph f` when it elaborates, so a goal still shows `graph f`.
  It is a way to type less and adds no concept. Recommended only when a
  statement is clearer with it, and not settled.
- Dot notation, `f.graph` or `f.range`. Lean looks for `Function.graph` in
  the root namespace and does not find `Aim.Function.graph`. The root
  namespace `Function` is Lean's own and already holds `Function.Injective`
  and `Function.Surjective`, so `f.Injective` would mean Lean's definition
  and not the project's. Not recommended.

Two larger devices were tried the same day, also in scratch and also not
written.

- A wrapper type, `structure Fn X Y` with the one field `toFun : X → Y`,
  made from a Lean function by `Fn.mk`. With a `CoeFun` instance `F x`
  applies it, `(Fn.mk f) x = f x` and `Fn.mk ⇑F = F` hold by `rfl`, and dot
  notation works because `Fn` is the project's type: `F.range`. It holds no
  information that `f` does not, and every Lean function, `fun`, `g ∘ f`
  and algebra operation would have to be wrapped to use it, against
  requirement 1. Not recommended for functions on whole types. The wrapper
  that does add information is `Map A B`, which carries the domain and
  codomain sets; `Map.ofFunction` is its `mk`.
- A class, `class HasGraph F X Y` with the one field `graphOf : F →
  Relation X Y`, and instances for `X → Y`, for `Relation X Y` and for a
  wrapper. A name is then defined once for every level,
  `rangeOf φ := (HasGraph.graphOf φ).range`, and a theorem stated once
  applies to a function and to a relation. Instance search was not
  ambiguous, because `Set` is a `def` and does not unfold to a function
  type. The cost is that a goal shows `(HasGraph.graphOf f).range` after
  unfolding, where a definition for functions alone shows
  `(graph f).range`. Recommended when `Map` is written and there are three
  levels to serve; with two levels a one-line definition for functions is
  simpler. Not settled.

### Views that need an order

Agreed on 3 December 2026 as part of the vocabulary. Not written; the first
consumer is convexity, where a function is convex exactly when its epigraph
is a convex set.

| Name | Meaning |
| --- | --- |
| `epigraph f` | the pairs `(x, y)` with `f x ≤ y`: the points on or above the graph |
| `hypograph f` | the pairs `(x, y)` with `y ≤ f x`: the points on or below the graph |

Both need only `[LE Y]`, and both are relations, so every set operation and
every relation view applies to them. Neither is single-valued in general.
The definitions and the first four statements below were typechecked in a
scratch file. The last statement awaits `Relation.comp`.

- `(x, y) ∈ epigraph f ↔ f x ≤ y`, and the same for `hypograph`.
- `graph f ⊆ epigraph f` and `graph f ⊆ hypograph f`, from reflexivity of
  `≤`.
- `epigraph f ∩ hypograph f = graph f`, from antisymmetry of `≤`.
- `epigraph f ⊆ epigraph g ↔ ∀ x, g x ≤ f x`: comparing two functions
  pointwise is inclusion of epigraphs.
- The epigraph is the graph followed by the order: `epigraph f` is
  `(Relation.ofPredicate (· ≤ ·)).comp (graph f)`.

The strict forms, with `<` in place of `≤`, wait for a statement that
needs them.

### Properties of the whole function

`Injective f`, `Surjective f`, `Bijective f`.

### Properties relative to sets

These say how a bare function behaves on sets it was not typed with. They
are the usual way to state "on `[a, b]`" in analysis, and they are what a
map's properties are bridged to.

| Lean name | Readable name | Meaning |
| --- | --- | --- |
| `MapsTo f A B` | | `f x ∈ B` for every `x ∈ A` |
| `InjOn f A` | `InjectiveOn` | `f` is injective on `A` |
| `SurjOn f A B` | `SurjectiveOn` | every element of `B` is `f x` for some `x ∈ A` |
| `BijOn f A B` | `BijectiveOn` | `MapsTo`, `InjOn` and `SurjOn` together |
| `EqOn f g A` | `AgreeOn` | `f x = g x` for every `x ∈ A` |

The readable names follow the `readable-names` rule and go in the Names
table of `conventions.json`.

### Inverses

- `LeftInverse g f` means `g (f x) = x` for all `x`. `RightInverse g f`
  means `f (g y) = y` for all `y`. Both are properties of a given pair.
- `InvOn g f A B` is the same pair of statements restricted to `A` and `B`.
- `inverse f h : Y → X`, for `h : Bijective f`, is the inverse function. It
  is noncomputable; see [Classical reasoning](#classical-reasoning).

Existence theorems are separate from the properties: an injective function
on a nonempty type has a left inverse, a surjective function has a right
inverse, and a function is bijective exactly when it has a two-sided inverse.

## Level 3: maps

Following Bourbaki, *Theory of Sets*, II, §3, no. 4, Definition 9, a
`Function A B` represents a correspondence whose graph is single-valued
and total on its source. The indices fix the endpoints, so `g.comp f` checks
the middle set by type. The four fields are `graph`, `isFunctionGraph`,
`toFun` and `agrees`. The graph certificate has fields `bounded`, `total`
and `singleValued`. The agreement field places every evaluator result in
the graph. `f.toCorrespondence` recovers the triple using the bound.
Equality at fixed endpoints reduces to graph
equality by an [extensionality exercise](../Aim/Relations/Functions/Theorems/Function.lean).

| Input | Constructor | Reverse direction |
| --- | --- | --- |
| `f : X → Y` | `Function.ofLean f` | `F.toLean` or ordinary application `F x` |
| `f : X → Y`, `h : MapsTo f A B` | `Mapping.ofMapsTo f h` | `F.toFun` on members of A |
| `f : {x // x ∈ A} → {y // y ∈ B}` | `Function.ofSubtype f` | `F.toSubtype` |
| Certified graph with an evaluator | `Function.ofCertified G h run agree` | `F.graph`, `F.toSubtype` |
| Certified graph alone | `Function.ofGraph G h` | `F.graph` |
| Correspondence | `Function.ofCorrespondence Γ h` | `F.toCorrespondence` |
| Bourbaki triple | `Function.ofTuple (G, A, B) h` | `F.toTuple` |

The last three constructors use unique choice. The others preserve the
supplied program. On a proper subset use `F.toSubtype ⟨x, hx⟩`. Its result
carries membership in the target. There is no automatic extension to X.

The [validation examples](../validation/lean/FunctionConversions.lean)
check that identity, composition, input restriction and inverse store the
diagonal, composite, restricted graph and inverse graph by definitional equality.
Use explicit constructors from Lean arrows. Only whole-type mappings have
automatic application to ordinary inputs. This avoids competing coercions
that can silently drop the output membership proof.

The kernel `G.inverse.comp G` relates inputs sharing an output. It is
symmetric and reflexive on `G.domain`. For a single-valued graph, the
kernel is an equivalence on that domain. For a function this is Bourbaki's
equivalence associated with the function (II, §6, no. 2, p. 114, PDF 121).
See the [kernel exercises](../Aim/Relations/Relation/Theorems/Properties.lean).

The remaining views and operations below are design targets where absent
from the interface.

### Views

| Name | Meaning |
| --- | --- |
| `φ.domain` | first projection of the graph, equal to `φ.source` by totality and containment |
| `φ.codomain` | the declared target `B`, also available as `φ.target` |
| `φ.graph` | the pairs `(x, φ x)` for `x ∈ A`, a `Relation X Y` |
| `φ.range` | the values attained, a subset of `B` |
| `φ.image S` | the values at points of `S` that lie in `A` |
| `φ.preimage T` | the points of `A` sent into `T` |
| `φ.fiber y` | the points of `A` sent to `y` |

`S` and `T` are sets of the ambient types `X` and `Y`, so no subtype appears
in a statement. A preimage and a fiber are always subsets of `A`. An image
ignores points outside `A`: `φ.image S = φ.image (S ∩ A)`.

### Properties

```lean
abbrev Function.Injective  (φ : Function A B) := φ.graph.Injective
abbrev Function.Surjective (φ : Function A B) := φ.graph.SurjectiveOn B
def Function.Bijective (φ : Function A B) : Prop := φ.Injective ∧ φ.Surjective
```

The inverse correspondence `φ.toCorrespondence.inverse` always exists.
`φ.inverse h` requires `h : φ.Bijective`. Its graph is the inverse graph and
its evaluator uses choice to recover the unique preimage.

### Equality

Three notions are kept apart.

| Notion | Statement | Compares |
| --- | --- | --- |
| Equality of maps | `φ = ψ` with `φ ψ : Map A B` | maps of the same type |
| Equality of graphs | `φ.graph = ψ.graph` | maps between subsets of the same `X` and `Y` |
| Agreement on a set | `EqOn f g S`, or `∀ x hx hx', φ.eval x hx = ψ.eval x hx'` on `S` | functions between the same `X` and `Y` |

- `Function.ext` states that maps of the same type agreeing at every point of `A` are equal.
- `Function.eq_iff_graph_eq` characterizes equality at fixed endpoints.
- `φ : Map A B` and `ψ : Map A' B'` have different types when the sets
  differ, so `φ = ψ` cannot be written. Their graphs are both of type
  `Relation X Y` and can be compared. Maps into different codomains can
  have the same graph and different surjectivity properties.
- Graph equality needs common ambient types. Maps between unrelated types
  cannot be compared this way at all.
- `Map.cast hA hB : Map A B → Map A' B'`, for `hA : A = A'` and `hB : B = B'`,
  moves a map between types that are equal but not written the same way,
  such as `Map (A ∪ ∅) B` and `Map A B`. It preserves the graph.

### Operations

| Name | Type | Meaning |
| --- | --- | --- |
| `ψ.comp φ` | `Map B C → Map A B → Map A C` | `φ` first, then `ψ` |
| `φ.restrict S h` | `φ : Mapping A B`, `h : S ⊆ A` | the same rule on S with target B |
| `φ.extendCodomain h` | `Map A B → B ⊆ B' → Map A B'` | a larger codomain |
| `φ.restrictCodomain h` | `Map A B → φ.range ⊆ B' → Map A B'` | any codomain containing the range |
| `φ.toRange` | `Map A B → Map A φ.range` | the codomain cut down to the range; always surjective |
| `φ.inverse h` | `Map A B → φ.Bijective → Map B A` | the inverse map; noncomputable |

Restriction is composition with an inclusion:
`φ.restrict S h = φ.comp (Map.inclusion h)` once inclusion is available.

**Extension** is a relation between maps, not an operation, because a map
has many extensions.

```lean
def Map.Extends (ψ : Map A' B') (φ : Map A B) : Prop := φ.graph ⊆ ψ.graph
```

`ψ.Extends φ` holds exactly when `A ⊆ A'` and `ψ` agrees with `φ` on `A`.
A map extends each of its restrictions. Particular extensions are built by
`φ.extend d` (to a bare function) and by union with another map (below).

## Set operations on functions

A function is its graph, and a graph is a set, so the set operations are the
operations on graphs. For relations this is literal: `R ∪ Q` is a relation.
For bare functions and maps, write the operation on the graphs. The result is
always a relation, and it is a function graph under the condition shown.

| Operation | Graph | A function when | Domain |
| --- | --- | --- | --- |
| union | `φ.graph ∪ ψ.graph` | `φ` and `ψ` agree wherever both are defined | `A ∪ A'` |
| intersection | `φ.graph ∩ ψ.graph` | always | where both are defined and agree |
| difference | `φ.graph \ ψ.graph` | always | the rest of `A` |
| inclusion | `φ.graph ⊆ ψ.graph` | | it is the statement `ψ.Extends φ` |
| complement | `φ.graphᶜ` | almost never | stays a relation |

The corresponding maps:

| Name | Type | Computable |
| --- | --- | --- |
| `φ.Compatible ψ` | `Prop`: `φ` and `ψ` agree on `A ∩ A'` | |
| `φ.agreement ψ` | `Set X`: the points where both are defined and agree | |
| `φ.union ψ h` | `Map (A ∪ A') (B ∪ B')`, for `h : φ.Compatible ψ` | no |
| `φ.inter ψ` | `Map (φ.agreement ψ) (B ∩ B')` | yes |
| `φ.diff ψ` | `Map (A \ φ.agreement ψ) B` | yes |

Each has a theorem saying its graph is the set operation on the graphs, for
example `(φ.union ψ h).graph = φ.graph ∪ ψ.graph`.

Notes on what this does and does not give.

- `φ ∪ ψ` cannot be written with the `∪` symbol on maps. The two maps have
  different types, the result has a third, and a compatibility proof is
  needed. The symbol is available on graphs; the map is `φ.union ψ h`.
- Maps with disjoint domains are always compatible. That case is definition
  by cases, or gluing.
- For two bare functions on the same type, `graph f ∪ graph g` is a function
  graph only when `f = g`. Union is useful once domains differ, so restrict
  first: `hf.toMap.union hg.toMap h`.
- The union of a compatible family or chain of maps, as used in arguments by
  Zorn's lemma, is deferred until such an argument is first needed.

## Products

The [Relations/Product backlog](../TODO.md#prod-001--relationsproduct)
starts with the Cartesian product. The other five products can follow in
any order. Each entry calls for a definition and a membership statement.

| ID | Status | Product | Membership |
| --- | --- | --- | --- |
| PROD-001a | planned | Cartesian product | `(x, y) ∈ A ×ˢ B ↔ x ∈ A ∧ y ∈ B`. Reuse `Set.prod` and `Set.mem_prod_iff`. |
| PROD-001b | planned | Indexed product | A function belongs when its value at each index belongs to the corresponding set. |
| PROD-001c | planned | Fiber product | For `p : A → C` and `q : B → C`, keep the pairs `(a, b)` in `A × B` with `p a = q b`. Taking `p = cod` and `q = dom` gives the composable pairs of arrows. |
| PROD-001d | done | Relative product of relations | [Graph.comp](../Aim/Relations/Graph/Interface/Graph.lean) and [Graph.mem_comp_iff](../Aim/Relations/Graph/Theorems/Graph/Comp.lean) give the definition and membership statement. The proof is written (1 January 2027). |
| PROD-001e | planned | Componentwise product of relations | The pair `((x, u), (y, v))` belongs exactly when `(x, y) ∈ R` and `(u, v) ∈ S`. |
| PROD-001f | planned | Cartesian power | An `n`-tuple belongs to `Aⁿ` when each entry belongs to `A`. This is the indexed product of a constant family over `n` indices. |

### Two sets

`A ×ˢ B : Set (X × Y)` is the set of pairs `(x, y)` with `x ∈ A` and `y ∈ B`.
The two sets may have different ambient types.

The projections are Lean's `Prod.fst` and `Prod.snd`, and they tie the
product to the relation level: `R.domain = image Prod.fst R` and
`R.range = image Prod.snd R`.

### An indexed family

```lean
def Set.iProd {I : Type v} {X : I → Type u} (A : (i : I) → Set (X i)) :
    Set ((i : I) → X i) :=
  {f | ∀ i, f i ∈ A i}
```

The product of a family is the set of functions that choose one element
from each member. An element of it is an ordinary Lean function on the index
type, so it is applied natively: `f i`.

- The notation is `∏ˢ i, A i`. The `ˢ` marks a product of sets, as in `×ˢ`,
  and leaves `∏` free for products of numbers.
- Each index may have its own ambient type. That generality is what lets
  `A ×ˢ B` be seen as the case of two indices.
- For a `Family I X`, where every member lies in one type, the product is
  `F.prodAll`, beside the existing `F.unionAll` and `F.interAll`.
- The projection at `i` is evaluation, `fun f => f i`.
- The set of all functions from `I` into a set `B` is the product of the
  constant family: `∏ˢ _i, B`.

The product is where the axiom of choice is stated: the product of a family
of nonempty sets is nonempty. That statement is the axiom, not a theorem to
prove without it.

## Partitions

A partition is a property of a `Collection X`, the existing type for a set
of sets. The definitions need sets only.

### Covers and partitions

| Name | Meaning |
| --- | --- |
| `C.Covers A` | every element of `A` lies in some member of `C` |
| `C.PairwiseDisjoint` | two different members of `C` are disjoint |
| `C.IsPartitionOf A` | every member is nonempty, the members are pairwise disjoint, and their union is `A` |
| `C.blockOf x` | the union of the members containing `x` |
| `Collection.singletons A` | the sets `{a}` for `a ∈ A` |
| `Collection.partitionsOf A` | the partitions of `A`, a set of collections |

For a partition of `A` and a point `x ∈ A`, `C.blockOf x` is the one member
containing `x`. It is defined as a union so that naming the block needs no
choice. The members of a partition are called its blocks.

An indexed family `F : Family I X` partitions `A` when `F.range` does and no
two indices give the same member.

### Refinement and coarsening

```lean
def Collection.Refines (C D : Collection X) : Prop :=
  ∀ S, S ∈ C → ∃ T, T ∈ D ∧ S ⊆ T
```

`C.Refines D` says `C` is finer: every member of `C` lies inside a member of
`D`. `D.Coarsens C` is the same statement read the other way, and is an
abbreviation, not a second definition.

Refinement is defined for all collections, so it applies to covers as well
as partitions. Open covers in topology are the other expected use.

| Name | Meaning |
| --- | --- |
| `C.commonRefinement D` | the nonempty sets `S ∩ T` with `S ∈ C`, `T ∈ D` |
| `Collection.singletons A` | the finest partition of `A` |
| `{A}` | the coarsest partition of `A`, when `A` is nonempty |

The empty set has exactly one partition, the empty collection.

### Partitions and equivalence relations

The two notions carry the same information, and each direction is a
definition.

| Name | Type | Meaning |
| --- | --- | --- |
| `R.classes A` | `Collection X` | the classes `R.image {a}` for `a ∈ A`; the quotient of `A` by `R` |
| `C.toRelation` | `Relation X X` | the pairs lying in one member of `C` |
| `R.quotientMap A` | `Map A (R.classes A)` | sends each point to its class |

The quotient is a collection, so it is a set like any other and a map can
have it as codomain. No new type is formed. Lean's `Quotient` is a separate
construction and is bridged when a number-system construction first needs
it.

### Partitions and functions

| Name | Type | Meaning |
| --- | --- | --- |
| `kernel f` | `Relation X X` | `(a, b)` with `f a = f b` |
| `fibers f` | `Collection X` | the nonempty fibers of `f` |

A map has the same two, `φ.kernel` and `φ.fibers`, relative to its domain.
Every function partitions its domain into fibers, and every partition arises
this way from its quotient map.

## Operations

An operation is a function whose inputs and output lie in the same set. The
algebra files already work this way, with bare `+` and `*` on a type.

```lean
abbrev UnaryOperation  (X : Type u) : Type u := X → X
abbrev BinaryOperation (X : Type u) : Type u := X → X → X
```

These are abbreviations, so nothing is wrapped. `fun a b => a + b`, the
union of sets and any other bare function of the right shape already is an
operation. The two names exist to give the laws a home: each law is a
statement about an operation, declared in that type's namespace, and written
`op.Associative` when `op` is declared as a `BinaryOperation`.

Each law is defined once, for an arbitrary operation. `+`, `*`, `∪` and `∩`
are then instances of the same statement, and a theorem that follows from
the laws alone is proved once.

Composition is an operation only on endomaps. `ψ.comp φ` for `φ ψ : Map A A`
is a `BinaryOperation (Map A A)`, and so is `g ∘ f` on `X → X`; these
instantiate the general laws. Composition of `Map A B` with `Map B C` has
three different types, so it is not a `BinaryOperation`. Its associativity
and identity laws are the typed statements listed for maps under
[Laws to state](#laws-to-state).

Below, `a ∗ b` abbreviates `op a b`.

Discussed with the user on 3 December 2026, and tried in a scratch file.
A first part was written on 8 December 2026, on the user's instruction:
`BinaryOperation`, the laws `Associative` and `Commutative`, the identity
and absorbing-element laws, distributivity, and `addition` and
`multiplication` (the operations written `+` and `*`), with a theorem for
each class saying it is the general law of one of them. See
[Files and namespaces](#files-and-namespaces). The other general laws are
not written.

- A law takes the operation alone: `Commutative op` is
  `∀ a b, op a b = op b a`. The type `X → X → X` already names the three
  sets. A set appears only when the carrier is a subset, and then it is a
  separate argument: `ClosedUnder op A`, `CommutativeOn op A`. The
  operation, the set and the closure proof are not bundled into one
  object, so `+`, `*`, `∪` and `∩` are operations as they stand. This is
  the shape of `IsPeanoSystem S f a`.
- A noun can be a statement about an operation and its identity,
  `IsCommMonoid op e`, used once for `+` with `0` and once for `*` with
  `1`. Whether this replaces the doubled bundles in
  `Aim/Algebra/Structures/Monoid.lean` is not decided.
- The notation mixins stay. A general law at `+` reads
  `(fun a b => a + b) a 0 = a`. `exact` accepts it for `a + 0 = a`, and
  `rw` does not find it in the goal.
- `op.Associative` works only when `op` is declared with the type
  `BinaryOperation X`. On a bare function the name is written in front:
  `BinaryOperation.Associative (fun a b => a + b)`.
- Notation for an abstract operation. A local infix can stand for a
  section variable `op`, which needs `variable {X} (op : X → X → X)` and so
  breaks the rule that a theorem writes its own type binders; it cannot
  pick up a theorem's own binder. A notation that carries the operation,
  `a ⋆[op] b`, keeps the rule and is no shorter than `op a b`.
  Recommended, and not settled: write `op a b` and `f a` in the general
  laws. Prefix, postfix and infix notation belong to the concrete
  operations, which have them already. Landau's `x'` cannot be a postfix,
  because Lean reads `x'` as a name.
- Commutativity needs only the two inputs alike. A distance has
  `d a b = d b a` with values in another type. The laws are stated for
  `X → X → X` first; the form for `X → X → Y` waits for the metric.

### Laws of one operation

Three laws have no sides.

| Name | Statement |
| --- | --- |
| `op.Associative` | `(a ∗ b) ∗ c = a ∗ (b ∗ c)` |
| `op.Commutative` | `a ∗ b = b ∗ a` |
| `op.Idempotent` | `a ∗ a = a` |

The rest come in a left, a right and a two-sided version. The two-sided
version is the conjunction of the other two.

| Law | Left | Right | Two-sided |
| --- | --- | --- | --- |
| identity element `e` | `op.IsLeftIdentity e`: `e ∗ a = a` | `op.IsRightIdentity e`: `a ∗ e = a` | `op.IsIdentity e` |
| absorbing element `z` | `op.IsLeftAbsorbing z`: `z ∗ a = z` | `op.IsRightAbsorbing z`: `a ∗ z = z` | `op.IsAbsorbing z` |
| `b` is an inverse of `a` | `op.IsLeftInverse e b a`: `b ∗ a = e` | `op.IsRightInverse e b a`: `a ∗ b = e` | `op.IsInverse e b a` |
| `inv` gives inverses | `op.IsLeftInverseOperation e inv`: `inv a ∗ a = e` | `op.IsRightInverseOperation e inv`: `a ∗ inv a = e` | `op.IsInverseOperation e inv` |
| `a` can be cancelled | `op.IsLeftCancellable a`: `a ∗ b = a ∗ c → b = c` for all `b c` | `op.IsRightCancellable a`: `b ∗ a = c ∗ a → b = c` for all `b c` | `op.IsCancellable a` |
| cancellation | `op.LeftCancellative`: every `a` is left cancellable | `op.RightCancellative`: every `a` is right cancellable | `op.Cancellative` |

Notes on the words.

- "Identity element" and "neutral element" are one notion. The Lean name is
  `Identity`; "neutral" is used only in prose.
- An inverse is always relative to a stated identity `e`, which is an
  argument and is not looked up.
- Existence is a separate statement: `op.HasIdentity` says some `e` is an
  identity, and `op.HasInverses e` says every element has an inverse.
- An absorbing element (`a ∗ 0 = 0`) is a different thing from the
  absorption law below, which relates two operations.

### Laws of two operations

| Law | Left | Right | Two-sided |
| --- | --- | --- | --- |
| distributivity | `mul.LeftDistributiveOver add`: `a ∗ (b + c) = a ∗ b + a ∗ c` | `mul.RightDistributiveOver add`: `(a + b) ∗ c = a ∗ c + b ∗ c` | `mul.DistributiveOver add` |

| Name | Statement |
| --- | --- |
| `op₁.Absorbs op₂` | `op₁ a (op₂ a b) = a` |

Absorption has one stated form, the one the set theorems use. The other
placements of `a` follow from commutativity and are added if an operation
that is not commutative needs them.

### Laws of a unary operation

| Name | Statement | Example |
| --- | --- | --- |
| `f.Involutive` | `f (f a) = a` | `-(-a) = a`, `Sᶜᶜ = S` |
| `f.DistributesOver op` | `f (a ∗ b) = f a ∗ f b` | `-(a + b) = -a + -b` |
| `f.Exchanges op₁ op₂` | `f (op₁ a b) = op₂ (f a) (f b)` | De Morgan: `(S ∪ T)ᶜ = Sᶜ ∩ Tᶜ` |

### Laws relative to a set

Every law above has a version with a trailing set, named with `On`, in which
the elements range over that set: `op.AssociativeOn A`,
`op.IsLeftIdentityOn e A`, `op.IsRightInverseOperationOn e inv A`. This is
the same pattern as `InjOn` beside `Injective`.

The project already needs this for inverses. A field's multiplicative
inverse is an inverse only on the nonzero elements, so `IsMulInvCancel` is
`IsRightInverseOperationOn` for the set `{a | a ≠ 0}`. The other `On`
versions are written when a statement first needs them.

Cancellation in a field is not an `On` law, and the two must be kept apart.

- **Cancellation within a subset** is `op.LeftCancellativeOn A`:
  `a ∗ b = a ∗ c → b = c` for `a`, `b` and `c` all in `A`.
- **Cancellation by the elements of a subset** restricts only the factor
  that is cancelled: `op.IsLeftCancellable a` for every `a ∈ A`, with `b` and
  `c` arbitrary.

The field theorem `a ≠ 0 → a * b = a * c → b = c` is the second kind, for
`A = {a | a ≠ 0}`: `b` and `c` may be zero. The first kind would be a weaker
statement. This is why cancellability is stated for one element.

`ClosedUnder op A` says `a ∗ b ∈ A` for all `a b ∈ A`. It is written as
`op.IsStable A`, Bourbaki's word, since 26 December 2026. A unary operation
closed on `A` is `MapsTo f A A`.

### Transitivity is not a law of operations

Transitivity, reflexivity and symmetry are laws of a relation: they say
which pairs belong to it. They are listed, with their own left and right
versions, under [Relations on one set](#relations-on-one-set).

### The existing algebra, restated

The mixin classes in `Aim/Algebra/Laws/Operation.lean` keep their names, their
lemmas and their role in `Field`. Each one is a general law at one notation, and
the bridge holds by definition.

| Mixin | General law |
| --- | --- |
| `IsAddAssoc X` | `Associative` for `+` |
| `IsAddComm X` | `Commutative` for `+` |
| `IsZeroAdd X` | `IsLeftIdentity 0` for `+` |
| `IsAddNegCancel X` | `IsRightInverseOperation 0 (-·)` for `+` |
| `IsMulAssoc X`, `IsMulComm X` | `Associative`, `Commutative` for `*` |
| `IsOneMul X` | `IsLeftIdentity 1` for `*` |
| `IsMulInvCancel X` | `IsRightInverseOperationOn 1 (·⁻¹) {a | a ≠ 0}` for `*` |
| `IsMulAdd X` | `LeftDistributiveOver` for `*` over `+` |

The field axioms are one-sided: a left identity, a right inverse and left
distributivity. `add_zero`, `neg_add_cancel` and `add_mul` supply the other side
from commutativity. That is one general theorem about sides, proved three
times today.

Since 3 December 2026 the other sides have mixins of their own, for the
natural numbers: `IsAddZero`, `IsMulOne`, `IsZeroMul`, `IsMulZero`,
`IsAddMul`, `IsAddLeftCancel` and `IsAddRightCancel`. In the general
vocabulary they are `IsRightIdentity 0` for `+`, `IsRightIdentity 1` for
`*`, `IsLeftAbsorbing 0` and `IsRightAbsorbing 0` for `*`,
`RightDistributiveOver`, `LeftCancellative` and `RightCancellative`. Since
8 December 2026 the general laws for the identity, the absorbing element
and distributivity are written, and
`Aim/Algebra/Theorems/BinaryOperation.lean` proves the bridge for each of
those classes. Cancellable, invertible and idempotent elements were
written on 26 December 2026 in `Aim/Algebra/Elements`; the laws of an inverse
operation are still not written.

The set theorems already proved are instances too.

| Set theorem | General law |
| --- | --- |
| `union_assoc`, `union_comm`, `union_self` | `∪` is associative, commutative, idempotent |
| `union_empty`, `empty_union` | `∅` is an identity for `∪` |
| `union_univ`, `univ_union` | `Set.univ` is absorbing for `∪` |
| `inter_univ`, `univ_inter` | `Set.univ` is an identity for `∩` |
| `inter_empty`, `empty_inter` | `∅` is absorbing for `∩` |
| `union_inter_self`, `inter_union_self` | each of `∪`, `∩` absorbs the other |
| `inter_union_distrib_left`, `inter_union_distrib_right` | `∩` distributes over `∪` on both sides |
| `union_inter_distrib_left`, `union_inter_distrib_right` | `∪` distributes over `∩` on both sides |
| `compl_compl` | complement is involutive |
| `compl_union`, `compl_inter` | complement exchanges `∪` and `∩` |

These theorems keep their names and proofs. A certificate file states each
as an instance of the general law, in the manner of a `Satisfies` file.

### Theorems proved once

These follow from the laws alone, so they hold for every operation.

- A left identity and a right identity of the same operation are equal.
  Hence an identity is unique. The same holds for absorbing elements.
- For an associative operation with identity, a left inverse and a right
  inverse of the same element are equal. Hence an inverse is unique.
- For a commutative operation, each left law is equivalent to its right
  law: identity, absorbing element, inverse, cancellation, distributivity.
- For an associative operation with identity, left inverses give left
  cancellation, and right inverses give right cancellation.
- If each of two operations absorbs the other, both are idempotent.

### Operations as functions

An operation is a function, so the earlier levels apply to it.

- `uncurry op : X × X → X` has a graph, images and preimages.
- `ClosedUnder op A ↔ MapsTo (uncurry op) (A ×ˢ A) A`, so a closed operation
  restricts to a map `Map (A ×ˢ A) A` through `.toMap`.
- `op.IsLeftCancellable a ↔ Injective (op a)`, and on the right for
  `fun b => op b a`. Cancellation within a subset is `InjOn (op a) A` for
  each `a ∈ A`.
- `op.IsLeftIdentity e ↔ op e = id`.
- `f.Involutive ↔ LeftInverse f f`, so an involutive operation is bijective.

## One vocabulary

`R : Relation X Y`, `f : X → Y`, `φ : Map A B`.

| Concept | Relation | Bare function | Map |
| --- | --- | --- | --- |
| domain | `R.domain` | `Set.univ` | `φ.domain` |
| codomain | not determined | `Set.univ` | `φ.codomain` |
| graph | `R` | `graph f` | `φ.graph` |
| range | `R.range` | `range f` | `φ.range` |
| image | `R.image S` | `image f S` | `φ.image S` |
| preimage | `R.preimage T` | `preimage f T` | `φ.preimage T` |
| fiber | `R.fiber y` | `fiber f y` | `φ.fiber y` |
| identity | `Relation.id A` | `id` | `Map.id A` |
| composition | `Q.comp R` | `g ∘ f` | `ψ.comp φ` |
| inverse | `R.inverse` | `inverse f h` | `φ.inverse h` |
| injective | `R.Injective` | `Injective f`, `InjOn f A` | `φ.Injective` |
| surjective | `R.SurjectiveOn B` | `Surjective f`, `SurjOn f A B` | `φ.Surjective` |
| bijective | [`R.Bijective`, `R.BijectiveOn A B`](#function-graphs) | `Bijective f`, `BijOn f A B` | `φ.Bijective` |
| restriction | `R.restrictDomain A` | `h.toMap` | `φ.restrict h` |
| extension | `R ⊆ Q` | | `ψ.Extends φ` |
| union, intersection, difference | `R ∪ Q`, `R ∩ Q`, `R \ Q` | on `graph f` | `φ.union ψ h`, `φ.inter ψ`, `φ.diff ψ` |

## Bridge theorems

These are the certificates that the three levels are one API. Each row of
the vocabulary table gets the two that apply.

Since 3 December 2026 a name at the function or map level is defined
through the graph. A line below of the form `range f = (graph f).range`
therefore holds by definition and is not a theorem to state. What is stated
in its place is the textbook form, such as `y ∈ range f ↔ ∃ x, f x = y` and
`Injective f ↔ ∀ a b, f a = f b → a = b`. The lines about `graph` itself,
about `g ∘ f` and `id`, and about `Map.ofGraph` and `Map.ofFunction` remain
theorems.

**Bare function to relation.**
- `(x, y) ∈ graph f ↔ f x = y`.
- `(graph f).IsFunctionGraph Set.univ Set.univ`.
- `range f = (graph f).range`, and likewise for `image`, `preimage`, `fiber`.
- `graph id = Relation.id Set.univ` and `graph (g ∘ f) = (graph g).comp (graph f)`.
- `Injective f ↔ (graph f).Injective`, and
  `Surjective f ↔ (graph f).SurjectiveOn Set.univ ↔ range f = Set.univ`.

**Map to relation.**
- `(x, y) ∈ φ.graph ↔ ∃ hx, φ.eval x hx = y`.
- `φ.graph.IsFunctionGraph A B`.
- `φ.range = φ.graph.range`, and likewise for `image`, `preimage`, `fiber`.
- `(Map.id A).graph = Relation.id A` and `(ψ.comp φ).graph = ψ.graph.comp φ.graph`.
- `φ.Injective ↔ φ.graph.Injective` and `φ.Surjective ↔ φ.graph.SurjectiveOn B`.
- `(φ.inverse h).graph = φ.graph.inverse`.

**Bare function to map.**
- `h.toMap.eval x hx = f x`, and `h.toMap.graph = (graph f).restrictDomain A`.
- `h.toMap.image S = image f (S ∩ A)` and `h.toMap.preimage T = A ∩ preimage f T`.
- `h.toMap.Injective ↔ InjOn f A` and `h.toMap.Surjective ↔ SurjOn f A B`.
- `(Map.ofFunction f).Injective ↔ Injective f`, and likewise for
  `Surjective` and `Bijective`.
- `(Map.ofFunction f).toFunction = f` and `Map.ofFunction φ.toFunction = φ`.

**Relation to map.**
- `(Map.ofGraph R h).graph = R`.
- `Map.ofGraph φ.graph _ = φ`.

## Laws to state

The statements are grouped here; each group is a theorem file. Proofs are
learner exercises marked `sorry`, except where a proof is needed for a
definition to be accepted.

- **Relations.** Inverse is an involution and reverses composition.
  Composition is associative and has identities. Domain and range of
  unions, inverses and composites.
- **Images and preimages under a relation.** The laws for `R.preimage` are
  those for `R.image` applied to the inverse.
  - Any relation: image is monotone and preserves unions, including indexed
    ones. `R.image (S ∩ S') ⊆ R.image S ∩ R.image S'`. `R.image Set.univ =
    R.range` and `R.preimage Set.univ = R.domain`. The
    [set operation exercises](../Aim/Relations/Graph/Theorems/ImageSetOperations.lean)
    include the relative complement bounds and arbitrary indexed families.
  - `R.Injective`: image preserves intersections.
  - `R.SingleValued`: preimage preserves intersections and differences, and
    `R.preimage (⋂ i, T i) = R.domain ∩ ⋂ i, R.preimage (T i)`.
  - `R.IsFunctionGraph A B`: `R.preimage Tᶜ = A \ R.preimage T`.
- **Images and preimages under a bare function.** Image preserves unions; it
  preserves intersections only up to inclusion, with equality when the
  function is injective. Preimage preserves unions, intersections,
  differences and complements, including indexed ones, and
  `preimage f Set.univ = Set.univ`. `image f S ⊆ T ↔ S ⊆ preimage f T`.
  `image f (preimage f T) ⊆ T`, with equality for all `T` exactly when `f` is
  surjective. `S ⊆ preimage f (image f S)`, with equality for all `S` exactly
  when `f` is injective. Image and preimage of a composite.
- **Images and preimages under a map.** These are the bare-function laws
  made relative to the domain `A`. They are separate statements.
  - `φ.preimage Set.univ = A` and `φ.preimage B = A`.
  - `φ.preimage Tᶜ = A \ φ.preimage T`. It is not `(φ.preimage T)ᶜ`, which
    contains every point outside `A`.
  - `φ.preimage (⋂ i, T i) = A ∩ ⋂ i, φ.preimage (T i)`. The `A ∩` matters
    when the index type is empty and can be dropped when it is not.
  - Unions, binary intersections and differences are preserved as for a
    bare function.
  - `φ.image S ⊆ T ↔ S ∩ A ⊆ φ.preimage T`.
  - `φ.image (φ.preimage T) = T ∩ φ.range`, so it equals `T` for all
    `T ⊆ B` exactly when `φ` is surjective.
  - `S ∩ A ⊆ φ.preimage (φ.image S)`, with equality for all `S ⊆ A` exactly
    when `φ` is injective.
- **Fibers.** The fibers of a function are pairwise disjoint and cover the
  domain; for a map they cover `A`. A fiber is nonempty exactly over the
  range. A function is injective exactly when no fiber has two elements, and
  surjective exactly when every fiber over the codomain is nonempty.
- **Injective, surjective, bijective.** Closure under composition, and the
  cancellation laws for composites.
- **Inverses.** Left inverse gives injective; right inverse gives surjective;
  two-sided inverse is equivalent to bijective and is unique.
- **Maps.** Extensionality. Identity and associativity of composition.
  Restriction of a restriction. Every map is surjective onto its range.
  `Extends` is reflexive and transitive, and antisymmetric on graphs.
- **Set operations.** Union is a function graph exactly when the maps are
  compatible. Intersection and difference always are. Disjoint domains give
  compatibility.
- **Products of two sets.** Monotone in each factor. Product of
  intersections is the intersection of products. Union distributes in each
  factor. `A ×ˢ B = ∅ ↔ A = ∅ ∨ B = ∅`. `image Prod.fst (A ×ˢ B) = A` when
  `B` is nonempty, and likewise for the second factor.
  `R ⊆ A ×ˢ B ↔ R.domain ⊆ A ∧ R.range ⊆ B`.
- **Indexed products.** Monotone. `∏ˢ i, (A i ∩ B i)` is the intersection of
  the two products. The product is empty when some member is empty. Over an
  empty index type it is `Set.univ`, which has one element. The image of the
  product under evaluation at `i` is contained in `A i`, with equality when
  the product is nonempty.
- **Partitions.** In a partition of `A`, each point of `A` lies in exactly
  one block, and `C.blockOf x` is that block. `Collection.singletons A` is a
  partition of `A`, and `{A}` is one when `A` is nonempty.
- **Refinement.** Reflexive and transitive on all collections. Antisymmetric
  on the partitions of one set, so a partial order there, with
  `Collection.singletons A` least and `{A}` greatest. For partitions of one
  set, `C.Refines D` exactly when every block of `D` is a union of blocks of
  `C`. The common refinement of two partitions is a partition, refines both,
  and is refined by anything that refines both.
- **Partitions and equivalences.** If `R` is an equivalence on `A` then
  `R.classes A` is a partition of `A`. If `C` is a partition of `A` then
  `C.toRelation` is an equivalence on `A`. Each construction undoes the
  other. For partitions of one set, `C.Refines D ↔ C.toRelation ⊆
  D.toRelation`, and the common refinement corresponds to the intersection
  of the relations. `Relation.id A` corresponds to `Collection.singletons A`
  and `A ×ˢ A` to `{A}`.
- **Partitions and functions.** `kernel f` is an equivalence and its classes
  are `fibers f`. `R.quotientMap A` is surjective, and when `R` is an
  equivalence on `A` its kernel is `R` and its fibers are the classes.
- **Operations.** The theorems listed under
  [Theorems proved once](#theorems-proved-once) and
  [Operations as functions](#operations-as-functions).

## Classical reasoning

Three different principles are involved. Lean supplies all three through
`Classical.choice`, and marks the definitions `noncomputable` alike, but
they are mathematically distinct and the documentation of each declaration
says which one it uses.

- **Unique choice.** A value is produced from a proof that exactly one
  exists. No selection among alternatives is made.
- **Case analysis.** The definition branches on whether a point belongs to a
  set, and membership in an arbitrary set cannot be decided by a program.
- **The axiom of choice.** One value is selected from each of many nonempty
  sets, with no rule that picks it.

| Declaration | Principle | Where |
| --- | --- | --- |
| `Map.ofGraph` | unique choice | the one output of each input |
| `inverse f h`, `φ.inverse h` | unique choice | the one preimage of each point |
| `φ.union ψ h` | case analysis | whether `x ∈ A` or `x ∈ A'` |
| `φ.extend d` | case analysis | whether `x ∈ A` |
| a left inverse of an injection | case analysis and unique choice | whether a point is in the range, then its one preimage |
| a right inverse of a surjection | axiom of choice | one preimage from each fiber |
| a product of nonempty sets is nonempty | axiom of choice | one element from each member; this is the axiom itself |
| a set meeting each block of a partition once | axiom of choice | one element from each block |

Everything else is defined without classical principles: `Map.ofFunction`,
`h.toMap`, `comp`, `restrict`, the codomain changes, `inter`, `diff`, and
every view. A map built from an executable Lean function can still be
evaluated.

This is not a claim that membership is decidable. A graph, a range or a
preimage is a set, and a set here is a predicate. It is defined without
choice, yet there is in general no algorithm that decides whether a given
element belongs to it.

Where a consumer needs a `union` or `extend` that can be evaluated, a
variant taking a decision procedure for membership in `A` can be added
then.

## Files and namespaces

```
Aim/SetTheory/Product.lean     Set.prod, ×ˢ, Set.iProd, ∏ˢ
Aim/SetTheory/Partition.lean   covers, partitions, refinement
Aim/Relations/Graph/Interface/Graph.lean         binary graphs
Aim/Relations/Graph/Theorems/Graph/Predicate.lean     predicate round trips
Aim/Relations/Graph/Theorems/Graph/DomainRange.lean   domain and range
Aim/Relations/Graph/Theorems/Graph/Inverse.lean       the inverse graph
Aim/Relations/Graph/Theorems/Graph/Image.lean         images, preimages, sections, fibers
Aim/Relations/Graph/Theorems/Graph/Comp.lean          membership in a composite
Aim/Relations/Graph/Theorems/Graph/Restrict.lean      restriction
Aim/Relations/Graph/Theorems/Graph/Kernel.lean        the kernel
Aim/Relations/Graph/Theorems/Graph/GraphAggregator.lean
Aim/Relations/Graph/Theorems/ImageSetOperations.lean   set operations under image and preimage
Aim/Relations/Graph/GraphAggregator.lean
Aim/Relations/Relation/Interface/Equivalence.lean relation laws, classes, quotient map
Aim/Relations/Relation/Interface/Standard.lean    the standard relations
Aim/Relations/Relation/Interface/Relation.lean    the type, views, operations
Aim/Relations/Graph/Interface/FunctionGraph.lean
Aim/Relations/Relation/Theorems/...
Aim/Relations/Relation/RelationAggregator.lean
Aim/Relations/Equivalence/               classes and the canonical mapping
Aim/Relations/Product/Product.lean        product symmetry
Aim/Relations/Product/Theorems/Product.lean   involution and fixed points
Aim/Relations/RelationsAggregator.lean
Aim/Relations/Functions/Interface/Function.lean    graph, range, image, preimage, fiber
Aim/Relations/Functions/Interface/Properties.lean  Injective, MapsTo, InjOn, inverses
Aim/Relations/Functions/Theorems/...
Aim/Relations/Functions/FunctionsAggregator.lean
Aim/Relations/Mappings/Interface/Mapping.lean     placeholder
Aim/Relations/Mappings/Theorems/Mapping.lean      placeholder
Aim/Relations/Mappings/MappingsAggregator.lean
Aim/Algebra/Operations/Interface/        operations as functions, stable subsets, translations
Aim/Algebra/Elements/                    identity, absorbing, idempotent, cancellable, invertible
Aim/Algebra/Laws/Operation.lean          the whole-type laws of an operation
```

The relation files are independent of functions. Functions import the
relation files they use. The mapping files are empty apart from boilerplate.
The `Map` examples above remain design sketches. Decide where each operation
belongs as we introduce it, keeping a single definition shared by its users.

The two folders `Equivalence/` and `Product/` under `Aim/Relations` were
added on 18 December 2026 at the user's word. The product symmetry now
induces `Graph.inverse`, whose two-sided inverse and inclusion laws form
the order isomorphism exercise. It remains undecided whether the equivalence material
planned above for `Interface/Equivalence.lean` goes into `Equivalence/`
instead. Since 26 December 2026 `Equivalence/Equivalence.lean` holds
`R.classes A` and the canonical mapping, which the quotient law needs.

A third folder, `Congruence/`, was added with them and moved the same day,
at the user's word, to `Aim/Algebra/UniversalAlgebra/CongruenceRelations/`.
Congruence relations are therefore outside this package. That folder can
import `Aim/Algebra/Laws/Operation.lean` for the operation and
`Aim/Relations` for the equivalence relation. Under `Aim/Relations` only the
relation algebra files import `Aim/Algebra`, for operations and their laws.

`Product/` holds, initially, the Cartesian product of two sets (decided by
the user on 18 December 2026). `Set.prod` and `×ˢ` are in
`Aim/SetTheory/Product.lean` and were not moved. The user added the same
day that other products will be put in the folder, that some things may be
moved, and that the products should be together. So `Product/` is the one
place for products. The [product plan](#products) lists the six products
agreed on 19 December 2026. File moves remain undecided.

`Laws/Operation.lean` exists since 30 November 2026 and holds the mixin
classes; the operation types and general laws of this design are added to it
when they are implemented. On 8 December 2026 `BinaryOperation`, its first
general laws, `addition` and `multiplication` were added to it; the
theorems about them are in `Aim/Algebra/Theorems/BinaryOperation.lean`. The
operation as a relation, `BinaryOperation.toRelation` (the graph of
`uncurry op`), was moved on 26 December 2026 to
`Aim/Algebra/Operations/Interface/LawOfComposition.lean`, with the theorems
that it is total and single-valued under `Operations/Theorems/`.
`BinaryOperation`, `addition` and `multiplication` moved to
`Operations/Interface/BinaryOperation.lean`, which imports nothing, and
`Laws/Operation.lean` imports only that file. It needs no sets, relations or
functions, so the natural numbers and the field files can both import it
without depending on each other. It is the central laws file that
`architecture/natural-numbers.md` defers; the two plans share it. The laws
relative to a set need `Aim.Set`, so they belong with closure in
`Aim/Algebra/Operations`.

Following the namespace rule, `Relation` and `Map` are types and hold their
own operations: `Aim.Relation.domain`, `Aim.Map.comp`. Notions about a bare
function belong to no project type, so they are declared directly in `Aim`:
`Aim.graph`, `Aim.image`, `Aim.Injective`. Inside `namespace Aim` the short
names refer to these.

## Conventions to record

Add to `Aim/Common/conventions.json` when the first file is written.

Variables:

| Letters | Stand for | Note |
| --- | --- | --- |
| `A`, `B`, `C` | a declared domain or codomain | sets, so uppercase |
| `R`, `Q` | a relation | a set of pairs, so uppercase; `R` also names a complete ordered field, never in the same file |
| `f`, `g` | a bare function | already listed |
| `φ`, `ψ`, `χ` | a map | |
| `op` | a binary operation | `mul`, `add` when two are compared |
| `e` | an identity element | |
| `z` | an absorbing element | already an element letter |

Deviations:

| Standard | Lean | Why |
| --- | --- | --- |
| `A × B` | `A ×ˢ B` | `×` is the product of types |
| `∏ A_i` | `∏ˢ i, A i` | `∏` is kept for products of numbers |
| `A / R`, `A / ∼` | `R.classes A` | `/` is division in a field |
| `[a]` | `R.image {a}` | brackets are list notation |
| `f : A → B` | `φ : Map A B` | `→` is between types; `A` and `B` are sets |
| `f[S]` | `image f S` | `f[S]` is Lean's indexing syntax |
| `f⁻¹[T]` | `preimage f T` | `⁻¹` is the inverse in a field |
| `f⁻¹(y)` as a set | `fiber f y` | the inverse image of a point has its own name |
| `f|_A` | `φ.restrict h` | no bar notation |
| `R⁻¹` | `R.inverse` | `⁻¹` is the inverse in a field |
| `Q ∘ R` | `Q.comp R` | `∘` is composition of Lean functions |
| `f ∪ g` | `φ.union ψ h`, or `∪` on graphs | the types differ and a proof is needed |
| `dom f`, `ran f` | `φ.domain`, `φ.range` | |

Names: `InjOn`, `SurjOn`, `BijOn`, `EqOn` with their readable forms above.

## Stages

Each stage is definitions with their membership lemmas, then the statements
of its laws. The next stage starts when most of the current stage is proved
and every statement the next stage depends on is proved. Other exercises
may stay open as visible `sorry`s; they are not hidden or deleted. Each
stage adds a short file of examples under `tests/`.

Stages 0 to 5 are the core and are kept small. Within stages 6 and 7 an
operation is implemented when a statement first needs it; the design
reserves its name and meaning until then.

0. Prerequisites: product of sets and pair binders.
1. Relations: the type, views, operations, and their laws.
2. Function graphs: the four properties, duality, `IsFunctionGraph`.
3. Bare functions: `graph`, `range`, `image`, `preimage`, `fiber`, and the
   set laws of images and preimages. This is the part SET-001 names, and it
   needs nothing from maps.
4. Injective, surjective, bijective, the properties relative to sets, and
   inverses as properties.
5. Maps: the structure, the computable constructors, evaluation,
   extensionality, the views, and their bridges to stages 3 and 4.
6. Map operations: identity, composition, inclusion, restriction, codomain
   changes, `Extends`.
7. Graphs to maps: `Map.ofGraph`, the round trips, inverse functions and
   maps, and `union`, `inter`, `diff`.

The operation laws are a separate track, since they depend on none of the
stages above.

- A. Operation laws on a whole type, the theorems proved once, and the
  certificates for the field mixins and the set theorems.
- B. Laws relative to a set, closure, and operations as functions. This
  needs stages 0, 3 and 4.

Partitions and products are a third track.

- C. Covers, partitions, blocks and refinement. These are statements about
  collections and need only the set files.
- D. The indexed product. It needs only the set files.
- E. The laws of a relation on one set, the standard relations, and the
  correspondence between partitions and equivalences. This needs stage 1
  and track C.
- F. Kernels, fibers as a collection, and the quotient map. This needs
  stages 3 and 5 and track E.

Deferred, each until its first consumer:

- A bridge from `R.classes A` to Lean's `Quotient`. The expected consumer is
  the construction of the integers, rationals or reals.
- The coarsest common coarsening of two partitions. It needs the transitive
  closure of a relation.
- A set of representatives for a partition.
- A product over a set of indices and not a whole index type, and the
  correspondence between `A ×ˢ B` and a product over two indices.
- Relations of more than two places, as subsets of an indexed product.
- Laws joining an operation and a relation, such as `a ≤ b → a + c ≤ b + c`.
  The expected consumer is a restatement of the ordered-field axioms.
- Unions of compatible families and chains.
- A bundled bijection between two sets, carrying both directions. The
  expected consumer was equinumerosity. The
  [cardinality design](cardinality.md) defines equinumerosity by a graph
  and does not need the bundle, so this waits for another consumer.
- Computable variants of `union` and `extend`.

## Not planned

- **Typeclasses for maps.** Nothing here needs instance inference. A class
  abstracting over "things that have a graph" would put its assumption on
  every theorem.
- **Bundling every function.** Bare functions stay the default. A map is
  built when a statement needs a set for its domain or codomain.
- **Domain and codomain as fields of a map.** Composition would need a proof
  and a cast, and equality of maps would compare functions on different
  subtypes. A single-valued relation covers the case of an unknown domain.
- **A total function with a declared domain as the stored representation.**
  Two such functions can agree on the domain and differ elsewhere, which
  breaks requirement 6.
- **Rewriting order theory over `Relation X X`.** `Relation.ofPredicate` links
  the two when a statement needs it.
- **Replacing the algebra mixins.** `IsAddAssoc` and the others stay as the
  classes `Field` is built from. The general laws sit beside them, joined by
  certificates.
- **Laws as typeclasses over an operation.** A general law is a statement
  that is proved and passed as a hypothesis. Instance inference stays with
  the notation mixins, where it already works.
