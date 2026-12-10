import Aim.MetricSpaces.Spaces.MetricBalls

/-! # Statements about balls, parked

Moved here from `Aim/MetricSpaces/Spaces/MetricBalls.lean` on
10 December 2026 at the user's word: everything that came after the five
proved lemmas about open balls. Nothing imports this file, and it is not
part of the build; `lake env lean MetricBallsParked.lean` checks it.

Every statement is open. A ball is written `openBall x r` or
`closedBall x r`; the notation was removed the same day. -/

namespace Aim

universe u v

lemma mem_closedBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x y : X} {ε : R} :
    y ∈ closedBall x ε ↔ dist y x ≤ ε := by

  sorry

lemma mem_closedBall' {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x y : X} {ε : R} :
    y ∈ closedBall x ε ↔ dist x y ≤ ε := by
  sorry

lemma center_mem_closedBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x : X} {ε : R} :
    x ∈ closedBall x ε ↔ 0 ≤ ε := by
  sorry

lemma closedBall_eq_empty {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x : X} {ε : R} :
    closedBall x ε = ∅ ↔ ε < 0 := by
  sorry

lemma nonempty_closedBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x : X} {ε : R} :
    (closedBall x ε).Nonempty ↔ 0 ≤ ε := by
  sorry

/-- An open ball fits inside another when the center distance plus its radius
is at most the outer radius. -/
lemma openBall_subset_openBall_of_dist_add_le {X : Type u} {R : Type v}
    [OrderedField R] [M : MetricSpace X R] {x y : X} {δ r : R}
    (h : dist x y + δ ≤ r) : openBall y δ ⊆ openBall x r := by
  sorry

/-- At a point inside an open ball, the remaining radius gives a ball inside it. -/
lemma openBall_interior_radial_gap {X : Type u} {R : Type v}
    [OrderedField R] [M : MetricSpace X R] {x y : X} {r : R}
    (hy : y ∈ openBall x r) :
    0 < r - dist x y ∧ openBall y (r - dist x y) ⊆ openBall x r := by
  sorry

/-- At a point outside a closed ball, the excess distance gives a ball in its complement. -/
lemma closedBall_exterior_radial_gap {X : Type u} {R : Type v}
    [OrderedField R] [M : MetricSpace X R] {x y : X} {r : R}
    (hy : y ∉ closedBall x r) :
    0 < dist x y - r ∧ openBall y (dist x y - r) ⊆ (closedBall x r)ᶜ := by
  sorry

lemma isOpen_openBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    (x : X) (r : R) : TopologicalSpace.IsOpen (openBall x r) := by
  sorry

lemma isClosed_closedBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    (x : X) (r : R) : TopologicalSpace.IsClosed (closedBall x r) := by
  sorry

lemma mem_interior_iff_openBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {S : Set X} {x : X} :
    x ∈ TopologicalSpace.interior S ↔ ∃ ε : R, 0 < ε ∧ openBall x ε ⊆ S := by
  sorry

lemma mem_exterior_iff_openBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {S : Set X} {x : X} :
    x ∈ TopologicalSpace.exterior S ↔ ∃ ε : R, 0 < ε ∧ openBall x ε ⊆ Sᶜ := by
  sorry

lemma mem_boundary_iff_openBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {S : Set X} {x : X} :
    x ∈ TopologicalSpace.boundary S ↔ ∀ ε : R, 0 < ε →
      (openBall x ε ∩ S).Nonempty ∧ (openBall x ε ∩ Sᶜ).Nonempty := by
  sorry

lemma mem_closure_iff_openBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {S : Set X} {x : X} :
    x ∈ TopologicalSpace.closure S ↔ ∀ ε : R, 0 < ε → (openBall x ε ∩ S).Nonempty := by
  sorry

/-- Half the distance between distinct centers gives a positive radius with disjoint open balls. -/
lemma disjoint_openBalls_half_dist {X : Type u} {R : Type v} [OrderedField R]
    [M : MetricSpace X R] {x y : X} (hxy : x ≠ y) :
    let r := dist x y / 2
    0 < r ∧ Set.Disjoint (openBall x r) (openBall y r) := by
  sorry

lemma closure_openBall_subset_closedBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    (x : X) (r : R) :
    TopologicalSpace.closure (openBall x r) ⊆ closedBall x r := by
  sorry

lemma openBall_eq_iUnion_closedBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    (x : X) (r : R) :
    openBall x r = Set.iUnion (fun s : {s : R // 0 < s ∧ s < r} => closedBall x s.val) := by
  sorry

lemma closedBall_eq_iInter_openBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    (x : X) (r : R) :
    closedBall x r = Set.iInter (fun ε : {ε : R // 0 < ε} => openBall x (r + ε.val)) := by
  sorry

-- The closed unit ball on the real line is the interval [-1, 1].
example {F : Type u} [Aim.CompleteOrderedField F] : Aim.Set F :=
  @Aim.closedBall F F _ Aim.MetricSpaces.RealLine 0 1

end Aim
