/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.SetTheory.Theorems.Product
import Aim.SetTheory.Theorems.Membership

/-!
# Sketch: relations, functions and mappings

This file is a sketch kept beside the design note
`architecture/relations-functions-maps.md` (TODO items SET-001 and SET-006).
It is not part of the library: nothing imports it and it is not under `Aim/`.
It is a recommendation written on 26 December 2026, not a settled decision.
It imports only the set files, never `Aim/Relations`, whose names it reuses.

To check it:

    lake env lean architecture/sketches/RelationsFunctionsMappings.lean

Seven statements are left as exercises with `sorry`: `Mapping.ext_graph` and
the six bridges in Part 4. No definition depends on them.

* A **relation** is a set of pairs. Every concept is defined here, once.
* A **function** is Lean's own `f : X → Y`. `graph f` is its set of pairs,
  so every relation concept applies to it. No new type is made.
* A **mapping** `Mapping A B` is a function between two *sets*. It stores a
  relation, the proof that it is a function graph, and a program.

Three rules keep the levels from drifting apart.

1. A concept is defined on relations. The other levels apply it to a graph.
2. Each concept has one name. There is no second name for `domain` or
   `converse`, because `rw` does not see through a second name.
3. An operation on mappings stores the operation on relations as its graph,
   so `(ψ.comp φ).graph = ψ.graph.comp φ.graph` holds by `rfl`.
-/

namespace Aim

universe u v w

-- # Part 1. Relations

/-- A relation is a set of ordered pairs.

Why an `abbrev` of `Set`: `∪`, `∩`, `\`, `⊆`, `∅` and every set theorem then
apply to relations with nothing restated. `Graph` would be a second name for
the same type, so there is only `Relation`. -/
abbrev Relation (X : Type u) (Y : Type v) [SetModel (X × Y)] := Set (X × Y)

namespace Relation

variable {X : Type u} {Y : Type v} {Z : Type w} [SetModel (X × Y)]

-- ## To and from Lean's relations

/-- Lean writes a relation as a predicate, such as `(· ≤ ·)`. This is the way in. -/
def ofPredicate (P : X → Y → Prop) : Relation X Y := {p | P p.1 p.2}

/-- The way back out to a Lean predicate. -/
def toPredicate (R : Relation X Y) : X → Y → Prop := fun x y => (x, y) ∈ R

-- ## Sets read off a relation

/-- The inputs that occur. It is computed from the pairs, so it can be
smaller than the set the author had in mind. -/
def domain [SetModel X] (R : Relation X Y) : Set X := {x | ∃ y : Y, (x, y) ∈ R}

/-- The outputs that occur.

There is no `codomain` here on purpose. The pairs do not determine the
declared target, so only a `Mapping` has a codomain. -/
def range [SetModel Y] (R : Relation X Y) : Set Y := {y | ∃ x : X, (x, y) ∈ R}

/-- The outputs of the inputs in `A`. -/
def image [SetModel X] [SetModel Y] (R : Relation X Y) (A : Set X) : Set Y :=
    {y | ∃ x : X, x ∈ A ∧ (x, y) ∈ R}

/-- The inverse image of `B`: the inputs with *some* output in `B`.

Why it is not defined as `R.converse.image B`: that would demand a set model
on `Y × X`. The equality is a theorem. No inverse function is needed. -/
def preimage [SetModel X] [SetModel Y] (R : Relation X Y) (B : Set Y) : Set X :=
    {x | ∃ y : Y, y ∈ B ∧ (x, y) ∈ R}

/-- All outputs of one input. For a function this has one element. -/
def sectionAt [SetModel Y] (R : Relation X Y) (x : X) : Set Y := {y | (x, y) ∈ R}

/-- All inputs of one output. -/
def fiber [SetModel X] (R : Relation X Y) (y : Y) : Set X := {x | (x, y) ∈ R}

-- ## Relations made from relations

/-- The identity on `A`, which is the diagonal of `A`. It takes a set,
because the identity mapping of `A` needs exactly these pairs. -/
def id [SetModel X] [SetModel (X × X)] (A : Set X) : Relation X X :=
    {p | p.1 ∈ A ∧ p.1 = p.2}

/-- Every pair reversed. It exists for every relation.

Why it is not called `inverse`: Bourbaki does call it that, but then one word
covers two things. Here `converse` always exists, and `Mapping.inverse`
needs a bijection. -/
def converse [SetModel (Y × X)] (R : Relation X Y) : Relation Y X := {p | (p.2, p.1) ∈ R}

/-- `Q.comp R` follows `R` first, then `Q`. The order matches Lean's `g ∘ f`. -/
def comp [SetModel (Y × Z)] [SetModel (X × Z)] (Q : Relation Y Z) (R : Relation X Y) :
    Relation X Z :=
    {p | ∃ y : Y, (p.1, y) ∈ R ∧ (y, p.2) ∈ Q}

/-- Keep the pairs whose input lies in `A`. This is how a Lean function on a
whole type is cut down to a set. -/
def restrict [SetModel X] (R : Relation X Y) (A : Set X) : Relation X Y :=
    {p | p ∈ R ∧ p.1 ∈ A}

/-- Two inputs are related when they share an output. For a function this is
`f a = f b`, the equivalence behind quotients. -/
def kernel [SetModel (Y × X)] [SetModel (X × X)] (R : Relation X Y) : Relation X X :=
    R.converse.comp R

-- ## Properties
-- Two pairs of mirror images: `converse` exchanges `SingleValued` with
-- `Injective`, and `TotalOn` with `SurjectiveOn`.

/-- At most one output for each input. -/
def SingleValued (R : Relation X Y) : Prop :=
    ∀ x : X, ∀ y₁ y₂ : Y, (x, y₁) ∈ R → (x, y₂) ∈ R → y₁ = y₂

/-- At most one input for each output. -/
def Injective (R : Relation X Y) : Prop :=
    ∀ y : Y, ∀ x₁ x₂ : X, (x₁, y) ∈ R → (x₂, y) ∈ R → x₁ = x₂

/-- At least one output for each input in `A`. It names a set because "every
input" has no meaning until the inputs are declared. Use `Set.univ` for a
whole type. -/
def TotalOn [SetModel X] (R : Relation X Y) (A : Set X) : Prop :=
    ∀ x : X, x ∈ A → ∃ y : Y, (x, y) ∈ R

/-- At least one input for each output in `B`. It names a set because
surjectivity depends on the declared target. -/
def SurjectiveOn [SetModel Y] (R : Relation X Y) (B : Set Y) : Prop :=
    ∀ y : Y, y ∈ B → ∃ x : X, (x, y) ∈ R

/-- The set-theoretic definition of a function from `A` to `B`.

Why a structure: a proof can say `h.total` where `∧` would need `h.2.1`. -/
structure IsFunctionGraph [SetModel X] [SetModel Y] (R : Relation X Y)
    (A : Set X) (B : Set Y) : Prop where
    bounded : R ⊆ A ×ˢ B
    total : R.TotalOn A
    singleValued : R.SingleValued

-- ## Membership
-- Proofs cite these lemmas and do not unfold the definitions.

theorem mem_converse_iff [SetModel (Y × X)] {R : Relation X Y} {x : X} {y : Y} :
    (y, x) ∈ R.converse ↔ (x, y) ∈ R := by
    exact Set.mem_setOf_iff

theorem mem_restrict_iff [SetModel X] {R : Relation X Y} {A : Set X} {x : X} {y : Y} :
    (x, y) ∈ R.restrict A ↔ (x, y) ∈ R ∧ x ∈ A := by
    exact Set.mem_setOf_iff

theorem mem_id_iff [SetModel X] [SetModel (X × X)] {A : Set X} {x y : X} :
    (x, y) ∈ id A ↔ x ∈ A ∧ x = y := by
    exact Set.mem_setOf_iff

theorem mem_comp_iff [SetModel (Y × Z)] [SetModel (X × Z)] {Q : Relation Y Z}
    {R : Relation X Y} {x : X} {z : Z} :
    (x, z) ∈ Q.comp R ↔ ∃ y : Y, (x, y) ∈ R ∧ (y, z) ∈ Q := by
    exact Set.mem_setOf_iff

end Relation

-- # Part 2. Functions are Lean's functions

section LeanFunctions

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]

/-- The set of pairs `(x, f x)`. This is the plug: it is the only thing that
turns a Lean function into a relation, and every definition in Part 1 then
applies to it.

Why no `Function` structure on whole types: it would hold nothing that `f`
does not, and every `fun` and `∘` would have to be wrapped. A structure named
`Aim.Function` would also capture `Function.comp` inside `Aim`. -/
def graph (f : X → Y) : Relation X Y := {p | p.2 = f p.1}

theorem mem_graph_iff {f : X → Y} {x : X} {y : Y} : (x, y) ∈ graph f ↔ y = f x := by
    exact Set.mem_setOf_iff

/-- Where a relation is expected, a Lean function may be written directly:
`R ∪ f` means `R ∪ graph f`. -/
instance : Coe (X → Y) (Relation X Y) := ⟨graph⟩

/-- The values of `f`. The short names below exist because they are used
constantly. Each is the relation's definition applied to `graph f`. -/
def range [SetModel Y] (f : X → Y) : Set Y := (graph f).range

/-- The values of `f` on `A`. -/
def image [SetModel X] [SetModel Y] (f : X → Y) (A : Set X) : Set Y := (graph f).image A

/-- The inverse image of `B` under `f`: the `x` with `f x ∈ B`. -/
def preimage [SetModel X] [SetModel Y] (f : X → Y) (B : Set Y) : Set X := (graph f).preimage B

/-- The solutions of `f x = y`. -/
def fiber [SetModel X] (f : X → Y) (y : Y) : Set X := (graph f).fiber y

end LeanFunctions

/-- `f` sends `A` into `B`. This is all that a Lean function must satisfy to
become a mapping from `A` to `B`. -/
def MapsTo {X : Type u} {Y : Type v} [SetModel X] [SetModel Y]
    (f : X → Y) (A : Set X) (B : Set Y) : Prop :=
    ∀ x : X, x ∈ A → f x ∈ B

-- # Part 3. Mappings between sets

/-- A mapping of `A` into `B`.

* `graph` is the function in the textbook sense.
* `isFunctionGraph` is the textbook definition of a function.
* `toFun` is a program, because Lean cannot compute from a set of pairs.
* `agrees` ties the program to the graph, so the graph determines it.

Why `A` and `B` are parameters and not fields: `ψ.comp φ` then typechecks
only when the middle sets match, and no equation such as `source = A` has to
be stored or rewritten with. -/
structure Mapping {X : Type u} {Y : Type v} [SetModel X] [SetModel Y] [SetModel (X × Y)]
    (A : Set X) (B : Set Y) where
    graph : Relation X Y
    isFunctionGraph : graph.IsFunctionGraph A B
    toFun : {x : X // x ∈ A} → {y : Y // y ∈ B}
    agrees : ∀ x, (x.val, (toFun x).val) ∈ graph

namespace Mapping

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [SetModel X] [SetModel Y] [SetModel (X × Y)] {A : Set X} {B : Set Y}

-- ## Data

/-- The declared source, read off the type. That it equals
`φ.graph.domain` is a theorem. -/
def domain (_ : Mapping A B) : Set X := A

/-- The declared target, read off the type. Only a mapping has one. -/
def codomain (_ : Mapping A B) : Set Y := B

/-- The values attained: a subset of the codomain, possibly smaller. -/
def range (φ : Mapping A B) : Set Y := φ.graph.range

/-- `S` is a set of the ambient type. Points of `S` outside `A` contribute nothing. -/
def image (φ : Mapping A B) (S : Set X) : Set Y := φ.graph.image S

/-- The inverse image. It always lies inside `A`. -/
def preimage (φ : Mapping A B) (T : Set Y) : Set X := φ.graph.preimage T

def fiber (φ : Mapping A B) (y : Y) : Set X := φ.graph.fiber y

-- ## Properties

def Injective (φ : Mapping A B) : Prop := φ.graph.Injective

/-- Every element of the *declared* target is attained. Enlarging `B` can
make this false without changing a single pair. -/
def Surjective (φ : Mapping A B) : Prop := φ.graph.SurjectiveOn B

def Bijective (φ : Mapping A B) : Prop := φ.Injective ∧ φ.Surjective

-- ## Lean functions in

/-- A Lean function on a whole type. The stored graph is `graph f` itself, so
what is known about `graph f` holds here by `rfl`. -/
def ofLean (f : X → Y) : Mapping (Set.univ : Set X) (Set.univ : Set Y) where
    graph := Aim.graph f
    isFunctionGraph := {
        bounded := fun _ _ => Set.mem_prod_iff.mpr ⟨Set.mem_univ, Set.mem_univ⟩
        total := fun x _ => ⟨f x, mem_graph_iff.mpr rfl⟩
        singleValued := fun _ _ _ h₁ h₂ =>
            (mem_graph_iff.mp h₁).trans (mem_graph_iff.mp h₂).symm }
    toFun := fun x => ⟨f x.val, Set.mem_univ⟩
    agrees := fun _ => mem_graph_iff.mpr rfl

/-- A Lean function used on chosen sets, such as squaring on `[0, 1]`. The
only obligation is that `f` sends `A` into `B`. The values of `f` outside `A`
are dropped from the graph, so they cannot affect a theorem. -/
def ofMapsTo (f : X → Y) (h : MapsTo f A B) : Mapping A B where
    graph := (Aim.graph f).restrict A
    isFunctionGraph := {
        bounded := fun ⟨x, y⟩ hp => by
            have hr := Relation.mem_restrict_iff.mp hp
            have hy : y = f x := mem_graph_iff.mp hr.1
            exact Set.mem_prod_iff.mpr ⟨hr.2, hy ▸ h x hr.2⟩
        total := fun x hx => ⟨f x, Relation.mem_restrict_iff.mpr ⟨mem_graph_iff.mpr rfl, hx⟩⟩
        singleValued := fun _ _ _ h₁ h₂ =>
            (mem_graph_iff.mp (Relation.mem_restrict_iff.mp h₁).1).trans
                (mem_graph_iff.mp (Relation.mem_restrict_iff.mp h₂).1).symm }
    toFun := fun x => ⟨f x.val, h x.val x.property⟩
    agrees := fun x => Relation.mem_restrict_iff.mpr ⟨mem_graph_iff.mpr rfl, x.property⟩

/-- A relation proved to be a function graph. This is the one place that
picks values by classical choice, so it is `noncomputable`. -/
noncomputable def ofGraph (R : Relation X Y) (h : R.IsFunctionGraph A B) : Mapping A B where
    graph := R
    isFunctionGraph := h
    toFun := fun x =>
        ⟨Classical.choose (h.total x.val x.property),
            (Set.mem_prod_iff.mp (h.bounded (Classical.choose_spec (h.total x.val x.property)))).2⟩
    agrees := fun x => Classical.choose_spec (h.total x.val x.property)

-- ## Lean functions out

/-- Back to an ordinary Lean function, when both sets are whole types. On a
smaller set there is no canonical value outside `A`, so none is invented. -/
def toLean (φ : Mapping (Set.univ : Set X) (Set.univ : Set Y)) (x : X) : Y :=
    (φ.toFun ⟨x, Set.mem_univ⟩).val

/-- Write `φ x` for `x` an element of `A`. The result carries `φ x ∈ B`. -/
instance : CoeFun (Mapping A B) (fun _ => {x : X // x ∈ A} → {y : Y // y ∈ B}) := ⟨toFun⟩

/-- On whole types write `φ x` with a plain `x : X`. It is declared second so
that Lean tries it first. -/
instance : CoeFun (Mapping (Set.univ : Set X) (Set.univ : Set Y)) (fun _ => X → Y) := ⟨toLean⟩

/-- Where a mapping on whole types is expected, write the Lean function. -/
instance : Coe (X → Y) (Mapping (Set.univ : Set X) (Set.univ : Set Y)) := ⟨ofLean⟩

-- ## Operations. Each stores the relation operation as its graph.

/-- The identity mapping of `A`. -/
def id (A : Set X) [SetModel (X × X)] : Mapping A A where
    graph := Relation.id A
    isFunctionGraph := {
        bounded := fun ⟨_, _⟩ hp => by
            have hd := Relation.mem_id_iff.mp hp
            exact Set.mem_prod_iff.mpr ⟨hd.1, hd.2 ▸ hd.1⟩
        total := fun x hx => ⟨x, Relation.mem_id_iff.mpr ⟨hx, rfl⟩⟩
        singleValued := fun _ _ _ h₁ h₂ =>
            (Relation.mem_id_iff.mp h₁).2.symm.trans (Relation.mem_id_iff.mp h₂).2 }
    toFun := fun x => x
    agrees := fun x => Relation.mem_id_iff.mpr ⟨x.property, rfl⟩

/-- `φ` first, then `ψ`. The program is composed too, so it still runs. -/
def comp [SetModel Z] [SetModel (Y × Z)] [SetModel (X × Z)] {C : Set Z}
    (ψ : Mapping B C) (φ : Mapping A B) : Mapping A C where
    graph := ψ.graph.comp φ.graph
    isFunctionGraph := {
        bounded := fun ⟨_, _⟩ hp => by
            obtain ⟨y, h₁, h₂⟩ := Relation.mem_comp_iff.mp hp
            exact Set.mem_prod_iff.mpr
                ⟨(Set.mem_prod_iff.mp (φ.isFunctionGraph.bounded h₁)).1,
                    (Set.mem_prod_iff.mp (ψ.isFunctionGraph.bounded h₂)).2⟩
        total := fun x hx =>
            ⟨_, Relation.mem_comp_iff.mpr ⟨_, φ.agrees ⟨x, hx⟩, ψ.agrees (φ.toFun ⟨x, hx⟩)⟩⟩
        singleValued := fun x z₁ z₂ h₁ h₂ => by
            obtain ⟨y₁, a₁, b₁⟩ := Relation.mem_comp_iff.mp h₁
            obtain ⟨y₂, a₂, b₂⟩ := Relation.mem_comp_iff.mp h₂
            have hy : y₁ = y₂ := φ.isFunctionGraph.singleValued x y₁ y₂ a₁ a₂
            subst hy
            exact ψ.isFunctionGraph.singleValued y₁ z₁ z₂ b₁ b₂ }
    toFun := fun x => ψ.toFun (φ.toFun x)
    agrees := fun x => Relation.mem_comp_iff.mpr ⟨_, φ.agrees x, ψ.agrees (φ.toFun x)⟩

/-- The inverse mapping. It asks for a proof of bijectivity, because the
converse is a function graph from `B` to `A` only then. Its graph is the
converse. It uses choice, since injectivity gives no program for solving
`φ x = y`. -/
noncomputable def inverse [SetModel (Y × X)] (φ : Mapping A B) (h : φ.Bijective) :
    Mapping B A :=
    ofGraph φ.graph.converse {
        bounded := fun ⟨_, _⟩ hp => by
            have hAB := Set.mem_prod_iff.mp
                (φ.isFunctionGraph.bounded (Relation.mem_converse_iff.mp hp))
            exact Set.mem_prod_iff.mpr ⟨hAB.2, hAB.1⟩
        total := fun y hy => by
            obtain ⟨x, hx⟩ := h.2 y hy
            exact ⟨x, Relation.mem_converse_iff.mpr hx⟩
        singleValued := fun y x₁ x₂ h₁ h₂ =>
            h.1 y x₁ x₂ (Relation.mem_converse_iff.mp h₁) (Relation.mem_converse_iff.mp h₂) }

/-- **Extensionality.** The graph determines the mapping. -/
theorem ext_graph {φ ψ : Mapping A B} (h : φ.graph = ψ.graph) : φ = ψ := by
    sorry

end Mapping

-- # Part 4. The bridges to Lean
-- These statements make the plug transparent: a fact proved in Lean's terms
-- can be used for the graph, and the other way round. They are exercises.

section Bridges

variable {X : Type u} {Y : Type v} {Z : Type w} [SetModel (X × Y)]

theorem mem_range_iff [SetModel Y] {f : X → Y} {y : Y} :
    y ∈ range f ↔ ∃ x : X, f x = y := by
    sorry

theorem mem_image_iff [SetModel X] [SetModel Y] {f : X → Y} {A : Set X} {y : Y} :
    y ∈ image f A ↔ ∃ x : X, x ∈ A ∧ f x = y := by
    sorry

/-- A function has one output, so "some output lies in `B`" becomes `f x ∈ B`. -/
theorem mem_preimage_iff [SetModel X] [SetModel Y] {f : X → Y} {B : Set Y} {x : X} :
    x ∈ preimage f B ↔ f x ∈ B := by
    sorry

/-- For Lean functions use Lean's own `f.Injective`. This says that it is the
project's notion. -/
theorem graph_injective_iff {f : X → Y} : (graph f).Injective ↔ f.Injective := by
    sorry

theorem graph_surjectiveOn_univ_iff [SetModel Y] {f : X → Y} :
    (graph f).SurjectiveOn Set.univ ↔ f.Surjective := by
    sorry

/-- Composing Lean functions and composing their graphs agree. -/
theorem graph_comp [SetModel (Y × Z)] [SetModel (X × Z)] (g : Y → Z) (f : X → Y) :
    graph (g ∘ f) = (graph g).comp (graph f) := by
    sorry

end Bridges

end Aim
