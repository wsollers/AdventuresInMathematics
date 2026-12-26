import Aim.SetTheory.Theorems.Subset
import Aim.Relations.Functions.Theorems.Graph
import Aim.Relations.Relation.Theorems.FunctionGraph

/-! Checks for single-valued and total relations and for the graph of a
function: what each definition denotes, that the graph is a relation, and
small relations that have one property and not the other. These check
definitions, not learner theorem exercises. -/

open scoped Aim

universe u v

-- ## The definitions

example {X : Type u} {Y : Type v} (R : Aim.Relation X Y) :
    R.SingleValued = ∀ x : X, ∀ y₁ y₂ : Y, (x, y₁) ∈ R → (x, y₂) ∈ R → y₁ = y₂ := by
    rfl

example {X : Type u} {Y : Type v} (R : Aim.Relation X Y) :
    R.Total = ∀ x : X, ∃ y : Y, (x, y) ∈ R := by
    rfl

example {X : Type u} {Y : Type v} (f : X → Y) :
    Aim.graph f = {p | p.2 = f p.1} := by
    rfl

example {X : Type u} {Y : Type v} (R : Aim.Relation X Y) (A : Aim.Set X) :
    R.TotalOn A = ∀ x : X, x ∈ A → ∃ y : Y, (x, y) ∈ R := by
    rfl

-- Every relation is total on the empty set, including the empty relation.
example {X : Type u} {Y : Type v} : (∅ : Aim.Relation X Y).TotalOn ∅ := by
    intro x hx
    exact absurd hx Aim.Set.notMem_empty

-- The graph of a function is a relation, and so a set of pairs.
example {X : Type u} {Y : Type v} (f : X → Y) : Aim.Relation X Y :=
    Aim.graph f

example {X : Type u} {Y : Type v} (f : X → Y) : Aim.Set (X × Y) :=
    Aim.graph f

-- A set theorem applies to a graph as stated.
example {X : Type u} {Y : Type v} (f : X → Y) : Aim.graph f ⊆ Aim.graph f := by
    exact Aim.Set.subset_refl (Aim.graph f)

-- ## The two properties are independent

-- The empty relation is single-valued: it has no pairs at all.
example {X : Type u} {Y : Type v} : (∅ : Aim.Relation X Y).SingleValued := by
    intro x y₁ y₂ h₁ _
    exact absurd h₁ Aim.Set.notMem_empty

-- The empty relation on the natural numbers is not total: `0` has no output.
example : ¬ (∅ : Aim.Relation Nat Nat).Total := by
    intro h
    obtain ⟨y, hy⟩ := h 0
    exact Aim.Set.notMem_empty hy

-- The relation holding every pair is total.
example : Aim.Graph.Total (Aim.Set.univ : Aim.Relation Nat Bool) := by
    intro x
    exact ⟨true, Aim.Set.mem_univ⟩

-- It is not single-valued: `0` has the two outputs `true` and `false`.
example : ¬ Aim.Graph.SingleValued (Aim.Set.univ : Aim.Relation Nat Bool) := by
    intro h
    have hEq : true = false := h 0 true false Aim.Set.mem_univ Aim.Set.mem_univ
    exact Bool.noConfusion hEq
