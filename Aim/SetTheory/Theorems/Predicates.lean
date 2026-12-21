import Aim.SetTheory.Predicates

/-! # Predicates on Sets: Learner Proofs -/

namespace Aim.Set

universe u

variable {X : Type u} [SetModel X]

/-- The chosen element of a nonempty set belongs to that set. -/
theorem Nonempty.some_mem {S : Set X}
    (hS : S.Nonempty) : hS.some ∈ S := by
  have chosen := Classical.choose_spec hS
  exact chosen

/-- Disjointness is symmetric. -/
theorem Disjoint.symm {S T : Set X}
    (h : Disjoint S T) : Disjoint T S := by
  intro x
  intro hit
  intro his
  exact (h x his) hit

/-- Overlap is symmetric. -/
theorem Overlaps.symm {S T : Set X}
    (h : Overlaps S T) : Overlaps T S := by
  unfold Overlaps
  unfold Overlaps at h
  obtain ⟨x, hs, ht⟩ := h
  exact ⟨x, ht, hs⟩

/-- Partial overlap is symmetric. -/
theorem PartiallyOverlaps.symm {S T : Set X}
    (h : PartiallyOverlaps S T) : PartiallyOverlaps T S := by
  obtain ⟨hov, hS, hT⟩ := h
  constructor
  . -- T and S overlap

    sorry
  . -- each of T and S has an element outside the other
    sorry

/-- Disjointness is the absence of overlap. -/
theorem disjoint_iff_not_overlaps (S T : Set X) :
    Disjoint S T ↔ ¬ Overlaps S T := by
  sorry

end Aim.Set
