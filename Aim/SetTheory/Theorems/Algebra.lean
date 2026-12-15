import Aim.SetTheory.Theorems.Subset

/-!
# Binary set algebra

Statements are exercises for the learner, ordered by dependency.
-/

namespace Aim
namespace Set

universe u v

/-- Union is commutative. -/
theorem union_comm {X : Type u} (S T : Set X) :
    S ∪ T = T ∪ S := by
  apply Set.ext
  intro x
  constructor
  . -- (⇒) an element of S ∪ T is in T ∪ S
    intro hxST
    rw [mem_union_iff]
    rw [mem_union_iff] at hxST
    rcases hxST with hxS | hxT
    . -- case x ∈ S
      right
      exact hxS
    . -- case x ∈ T
      left
      exact hxT
  . -- (⇐) an element of T ∪ S is in S ∪ T
    intro hxTS
    rw [mem_union_iff]
    rw [mem_union_iff] at hxTS
    rcases hxTS with hxT | hxS
    . -- case x ∈ T
      right
      exact hxT
    . -- case x ∈ S
      left
      exact hxS

/-- Union is associative. -/
theorem union_assoc {X : Type u} (S T U : Set X) :
    (S ∪ T) ∪ U = S ∪ (T ∪ U) := by
  apply Set.ext
  intro x
  constructor
  . -- (⇒) regroup to the right
    intro hx
    rw [mem_union_iff]
    rw [mem_union_iff]
    rw [mem_union_iff] at hx
    rw [mem_union_iff] at hx
    rcases hx with hxST | hxU
    . -- case x ∈ S ∪ T
      rcases hxST with hxS | hxT
      . exact Or.inl hxS
      . exact Or.inr (Or.inl hxT)
    . -- case x ∈ U
      exact Or.inr (Or.inr hxU)
  . -- (⇐) regroup to the left
    intro hx
    rw [mem_union_iff]
    rw [mem_union_iff]
    rw [mem_union_iff] at hx
    rw [mem_union_iff] at hx
    rcases hx with hxS|hxT|hxU
    . exact Or.inl (Or.inl hxS)
    . exact Or.inl (Or.inr hxT)
    . exact Or.inr hxU

/-- Union is idempotent. -/
theorem union_self {X : Type u} (S : Set X) :
    S ∪ S = S := by
  apply Set.ext
  intro x
  constructor
  . -- (⇒) both cases give x ∈ S
    intro hx
    rw [mem_union_iff] at hx
    rcases hx with hxS | hxS
    . -- case x ∈ S, from the left
      exact hxS
    . -- case x ∈ S, from the right
      exact hxS
  . -- (⇐) an element of S is in S ∪ S
    intro hxS
    rw [mem_union_iff]
    left
    exact hxS

/-- Inter is commutative. -/
theorem inter_comm {X : Type u} (S T : Set X) :
    S ∩ T = T ∩ S := by
  apply Set.ext
  intro x
  constructor
  . -- (⇒) swap the two memberships
    intro hxST
    rw [mem_inter_iff]
    rw [mem_inter_iff] at hxST
    obtain ⟨hxS, hxT⟩ := hxST
    have hxTS := And.intro hxT hxS
    exact hxTS
  . -- (⇐) swap them back
    intro hxTS
    rw [mem_inter_iff]
    rw [mem_inter_iff] at hxTS
    obtain ⟨hxT, hxS⟩ := hxTS
    have hxST := And.intro hxS hxT
    exact hxST

/-- Inter is associative. -/
theorem inter_assoc {X : Type u} (S T U : Set X) :
    (S ∩ T) ∩ U = S ∩ (T ∩ U) := by
  apply Set.ext
  intro x
  rw [mem_inter_iff]
  rw [mem_inter_iff]
  rw [mem_inter_iff]
  rw [mem_inter_iff]
  constructor
  . -- (⇒) regroup to the right
    intro hx
    obtain ⟨hxST, hxU⟩ := hx
    obtain ⟨hxS, hxT⟩ := hxST
    have hgoal := And.intro hxS ( And.intro hxT hxU )
    exact hgoal
  . -- (⇐) regroup to the left
    intro hx
    obtain ⟨hxS, hxTU⟩ := hx
    obtain ⟨hxT, hxU⟩ := hxTU
    have hgoal := And.intro ( And.intro hxS hxT ) hxU
    exact hgoal

/-- Inter is idempotent. -/
theorem inter_self {X : Type u} (S : Set X) :
    S ∩ S = S := by
  apply Set.ext
  intro x
  constructor
  . -- (⇒) take the first membership
    intro hx
    rw [mem_inter_iff] at hx
    have hxS := hx.1
    exact hxS
  . -- (⇐) use x ∈ S twice
    intro hxS
    rw [mem_inter_iff]
    constructor
    . -- x ∈ S
      exact hxS
    . -- x ∈ S again
      exact hxS

/-- Empty is a right identity for union. -/
theorem union_empty {X : Type u} (S : Set X) :
    S ∪ ∅ = S := by
  apply Set.ext
  intro x
  constructor
  . -- (⇒) x is in S, since nothing is in ∅
    intro hx
    rw [mem_union_iff] at hx
    rcases hx with hxS | hxEmpty
    . -- case x ∈ S
      exact hxS
    . -- case x ∈ ∅: impossible
      contradiction
  . -- (⇐) an element of S is in S ∪ ∅
    intro hxS
    rewrite [mem_union_iff]
    left
    exact hxS

/-- Empty is a left identity for union. -/
theorem empty_union {X : Type u} (S : Set X) :
    ∅ ∪ S = S := by
  apply Set.ext
  intro x
  constructor
  . -- (⇒) x is in S, since nothing is in ∅
    intro hx
    rw [mem_union_iff] at hx
    rcases hx with hxEmpty | hxS
    . -- case x ∈ ∅: impossible
      contradiction
    . -- case x ∈ S
      exact hxS
  . -- (⇐) an element of S is in ∅ ∪ S
    intro hxS
    rewrite [mem_union_iff]
    right
    exact hxS

/-- Universal is a right identity for intersection. -/
theorem inter_univ {X : Type u} (S : Set X) :
    S ∩ univ = S := by
  apply Set.ext
  intro x
  constructor
  . -- (⇒) take the first membership
    intro hx
    obtain ⟨hxS, hxUniv⟩ := hx
    exact hxS
  . -- (⇐) every element is in univ
    intro hxS
    have hSuniv := subset_univ S
    rw [mem_inter_iff]
    constructor
    . -- x ∈ S
      exact hxS
    . -- x ∈ univ
      apply mem_univ

/-- Universal is a left identity for intersection. -/
theorem univ_inter {X : Type u} (S : Set X) :
    univ ∩ S = S := by
  apply Set.ext
  intro x
  constructor
  . -- (⇒) take the second membership
    intro hx
    rw [mem_inter_iff] at hx
    obtain ⟨hxUniv, hxS⟩ := hx
    exact hxS
  . -- (⇐) every element is in univ
    intro hxS
    rw [mem_inter_iff]
    have hxUniv : x ∈ univ := trivial
    have hgoal := And.intro hxUniv hxS
    exact hgoal

/-- Union with universal is universal. -/
theorem union_univ {X : Type u} (S : Set X) :
    S ∪ univ = univ := by
  apply Set.ext
  intro x
  constructor
  . -- (⇒) every element is in univ
    intro hx
    trivial
  . -- (⇐) x ∈ univ is the right-hand part
    intro hxUniv
    rw [mem_union_iff]
    right
    exact hxUniv

/-- Universal union a set is universal. -/
theorem univ_union {X : Type u} (S : Set X) :
    univ ∪ S = univ := by
  apply Set.ext
  intro x
  rw [mem_union_iff]
  constructor
  . -- (⇒) every element is in univ
    intro hx
    have hxUniv : x ∈ univ := trivial
    exact hxUniv
  . -- (⇐) x ∈ univ is the left-hand part
    intro hxUniv
    left
    exact hxUniv

/-- Intersection with empty is empty. -/
theorem inter_empty {X : Type u} (S : Set X) :
    S ∩ ∅ = ∅ := by
  apply Set.ext
  intro x
  constructor
  . -- (⇒) take the membership in ∅
    intro hx
    rw [mem_inter_iff] at hx
    obtain ⟨hxS, hxEmpty⟩ := hx
    exact hxEmpty
  . -- (⇐) nothing is in ∅
    intro hxEmpty
    rw [mem_inter_iff]
    contradiction

/-- Empty intersect a set is empty. -/
theorem empty_inter {X : Type u} (S : Set X) :
    ∅ ∩ S = ∅ := by
  apply Set.ext
  intro x
  constructor
  . -- (⇒) take the membership in ∅
    intro hx
    obtain ⟨hxEmpty, hxS⟩ := hx

    exact hxEmpty
  . -- (⇐) nothing is in ∅
    intro hxEmpty
    rw [mem_inter_iff]
    constructor
    . -- x ∈ ∅
      exact hxEmpty
    . -- x ∈ S: nothing is in ∅
      contradiction

/-- Union absorbs intersection. -/
theorem union_inter_self {X : Type u} (S T : Set X) :
    S ∪ (S ∩ T) = S := by
    apply Set.ext
    intro x
    rw [mem_union_iff]
    rw [mem_inter_iff]
    constructor
    . -- (⇒) both cases give x ∈ S
      intro hx
      rcases hx with hxS | hxST
      . -- case x ∈ S
        exact hxS
      . -- case x ∈ S ∩ T
        have hxS := hxST.1
        exact hxS
    . -- (⇐) x ∈ S is the left-hand part
      intro hxS
      constructor
      . -- x ∈ S
        exact hxS

/-- Intersection absorbs union. -/
theorem inter_union_self {X : Type u} (S T : Set X) :
    S ∩ (S ∪ T) = S := by
  apply Set.ext
  intro x
  rw [mem_inter_iff]
  rw [mem_union_iff]
  constructor
  . -- (⇒) take the first membership
    intro hx
    have hxS := hx.1
    exact hxS
  . -- (⇐) x ∈ S gives both parts
    intro hxS
    constructor
    . -- x ∈ S
      exact hxS
    . -- x ∈ S ∪ T
      left
      exact hxS

/-- Intersection distributes over union on the left. -/
theorem inter_union_distrib_left {X : Type u} (S T U : Set X) :
    S ∩ (T ∪ U) = (S ∩ T) ∪ (S ∩ U) := by
  apply Set.ext
  intro x
  rw [mem_inter_iff]
  rw [mem_union_iff]
  rw [mem_union_iff]
  rw [mem_inter_iff]
  rw [mem_inter_iff]
  constructor
  . -- (⇒) split on x ∈ T or x ∈ U
    intro hx
    have hxS := hx.1
    have hxTU := hx.2
    rcases hxTU with hxT | hxU
    . -- case x ∈ T
      exact Or.inl (And.intro hxS hxT)
    . -- case x ∈ U
      exact Or.inr (And.intro hxS hxU)
  . -- (⇐) each case gives x ∈ S and one of T, U
    intro hx
    rcases hx with hxST | hxSU
    . -- case x ∈ S ∩ T
      have hxS := hxST.1
      have hxT := hxST.2
      exact And.intro hxS (Or.inl hxT)
    . -- case x ∈ S ∩ U
      have hxS := hxSU.1
      have hxU := hxSU.2
      exact And.intro hxS (Or.inr hxU)

/-- Intersection distributes over union on the right. -/
theorem inter_union_distrib_right {X : Type u} (S T U : Set X) :
    (S ∪ T) ∩ U = (S ∩ U) ∪ (T ∩ U) := by
  apply Set.ext
  intro x
  rw [mem_union_iff]
  rw [mem_inter_iff]
  rw [mem_union_iff]
  rw [mem_inter_iff]
  rw [mem_inter_iff]
  constructor
  . -- (⇒) split on x ∈ S or x ∈ T
    intro hx
    have hxU := hx.2
    have hxST := hx.1
    rcases hxST with hxS | hxT
    . -- case x ∈ S
      exact Or.inl (And.intro hxS hxU)
    . -- case x ∈ T
      exact Or.inr ( And.intro hxT hxU)
  . -- (⇐) each case gives one of S, T and x ∈ U
    intro hx
    rcases hx with hxSU | hxTU
    . -- case x ∈ S ∩ U
      have hxS := hxSU.1
      have hxU := hxSU.2
      exact And.intro (Or.inl hxS) hxU
    . -- case x ∈ T ∩ U
      have hxT := hxTU.1
      have hxU := hxTU.2
      exact And.intro (Or.inr hxT) hxU

/-- Union distributes over intersection on the left. -/
theorem union_inter_distrib_left {X : Type u} (S T U : Set X) :
    S ∪ (T ∩ U) = (S ∪ T) ∩ (S ∪ U) := by
  apply Set.ext
  intro x
  simp only [mem_union_iff, mem_inter_iff]
  constructor
  · intro hall
    rcases hall with hxS | hxTU
    · exact And.intro (Or.inl hxS) (Or.inl hxS)
    · obtain ⟨hxT, hxU⟩ := hxTU
      exact And.intro (Or.inr hxT) (Or.inr hxU)
  · intro hall
    obtain ⟨hxST, hxSU⟩ := hall
    rcases hxST with hxS | hxT
    · exact Or.inl hxS
    · rcases hxSU with hxS | hxU
      · exact Or.inl hxS
      · exact Or.inr (And.intro hxT hxU)

/-- Union distributes over intersection on the right. -/
theorem union_inter_distrib_right {X : Type u} (S T U : Set X) :
    (S ∩ T) ∪ U = (S ∪ U) ∩ (T ∪ U) := by
  rw [union_comm (S ∩ T) U]
  rw [union_inter_distrib_left]
  rw [union_comm U S, union_comm U T]

end Set
end Aim
