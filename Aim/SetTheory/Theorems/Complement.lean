import Aim.SetTheory.Theorems.Algebra

/-!
# Complements and set duality

Statements are exercises for the learner, ordered by dependency.
-/

namespace Aim
namespace Set

universe u v

/-- The complement of empty is universal. -/
theorem compl_empty {X : Type u}  :
    (∅ : Set X)ᶜ = univ := by
  apply Set.ext
  intro x
  constructor
  . -- (⇒) every element is in univ
    intro hx
    rw [mem_compl_iff] at hx
    exact mem_univ
  . -- (⇐) nothing is in ∅
    intro hxUniv
    rw [mem_compl_iff]
    exact notMem_empty

/-- The complement of universal is empty. -/
theorem compl_univ {X : Type u}  :
    (Set.univ : Set X)ᶜ = ∅ := by
  apply Set.ext
  intro x
  constructor
  . -- (⇒) x ∉ univ is impossible
    intro hxnUniv
    rw [mem_compl_iff] at hxnUniv
    have hcontradiction := hxnUniv mem_univ
    contradiction
  . -- (⇐) nothing is in ∅
    intro hxEmpty
    change False at hxEmpty
    contradiction

/-- Complement is an involution (classical). -/
theorem compl_compl {X : Type u} (S : Set X) :
    Sᶜᶜ = S := by
  apply Set.ext
  intro x
  rw [mem_compl_iff]
  rw [mem_compl_iff]
  constructor
  . -- (⇒) remove the double negation
    intro hnn
    rw [Classical.not_not] at hnn
    exact hnn
  . -- (⇐) add the double negation
    intro hxS
    rw [Classical.not_not]
    exact hxS

/-- De Morgan: complement exchanges union with intersection. -/
theorem compl_union {X : Type u} (S T : Set X) :
    (S ∪ T)ᶜ = Sᶜ ∩ Tᶜ := by
  apply Set.ext
  intro x
  rw [mem_compl_iff]
  rw [mem_inter_iff]
  rw [mem_compl_iff]
  rw [mem_compl_iff]
  constructor
  . -- (⇒) De Morgan: not in S ∪ T gives not in S and not in T
    intro hx
    rw [mem_union_iff] at hx
    rw [not_or] at hx
    exact hx
  . -- (⇐) De Morgan, the other way
    intro hboth
    rw [mem_union_iff]
    rw [not_or]
    exact hboth

/-- De Morgan: complement exchanges intersection with union (classical). -/
theorem compl_inter {X : Type u} (S T : Set X) :
    (S ∩ T)ᶜ = Sᶜ ∪ Tᶜ := by
  apply Set.ext
  intro x
  constructor
  . -- (⇒) De Morgan: not in S ∩ T gives not in S or not in T
    intro hx
    rw [mem_union_iff]
    rw [mem_compl_iff] at hx
    rw [mem_inter_iff] at hx
    rw [mem_compl_iff]
    rw [mem_compl_iff]
    rw [Classical.not_and_iff_not_or_not] at hx
    exact hx
  . -- (⇐) either denial refutes x ∈ S ∩ T
    intro hx
    rw [mem_union_iff] at hx
    rw [mem_compl_iff]
    rw [mem_inter_iff]
    rw [mem_compl_iff] at hx
    rw [mem_compl_iff] at hx
    intro hxST
    rcases hxST with ⟨hxS, hxT⟩
    rcases hx with hxnS | hxnT
    . have hContra : False := hxnS hxS
      cases hContra
    . have hContra : False := hxnT hxT
      cases hContra

/-- Complement reverses inclusion. -/
theorem compl_subset_compl {X : Type u} {S T : Set X} (hST : S ⊆ T) :
    Tᶜ ⊆ Sᶜ := by
  rw [subset_def]
  intro x hxnT
  rw [mem_compl_iff] at hxnT
  rw [mem_compl_iff]
  rw [subset_def] at hST
  have himp := hST x
  have hcontra : x ∉ T → x ∉ S := mt himp
  exact hcontra hxnT

/-- Complement transfers inclusion to the reversed inclusion (classical). -/
theorem subset_iff_compl_subset_compl {X : Type u} {S T : Set X} :
    S ⊆ T ↔ Tᶜ ⊆ Sᶜ := by
  sorry

/-- Complement reflects equality (classical). -/
theorem compl_eq_compl_iff {X : Type u} {S T : Set X} :
    Sᶜ = Tᶜ ↔ S = T := by
  sorry

/-- A set and its complement have empty intersection. -/
theorem inter_compl_self {X : Type u} (S : Set X) :
    S ∩ Sᶜ = ∅ := by
  sorry

/-- A set and its complement cover the ambient type (classical). -/
theorem union_compl_self {X : Type u} (S : Set X) :
    S ∪ Sᶜ = univ := by
  sorry

end Set
end Aim
