/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.MetricSpaces.Spaces.MetricSpaces

/-!
# Balls in a metric space

The open ball with center `x` and radius `r` in a metric space, and the
theorems that hand back a radius: given an element inside a ball, an
interval or an intersection of two balls, a positive radius whose ball stays
inside it.

The first lemmas characterize membership and nonemptiness of an open ball.

It is meant as a toolkit. A proof in analysis says "take a radius small
enough" in one step; without these theorems that step goes down through
intervals, `abs`, `min` and `<` each time. Stated here once, the step is one
citation. A draft list of statements, compiled in a scratch file on
8 December 2026, is Q34 of `Aim/Topology/Topology/NOTES.md`.

Throughout, `X` is the set of points of a metric space with distances in
`R`, `x`, `y` and `z` are elements of `X`, and `r`, `s` and `ε` are elements
of `R`.

The order of the material is to follow Sutherland, *Introduction to Metric
and Topological Spaces*, chapter 5. The design is in
`architecture/spaces-and-euclidean-notes.md`, step 9 of the order of work.
-/

namespace Aim

universe u v

def openBall {X : Type u} {R : Type v} [OrderedField R]
    [M : MetricSpace X R] (location : X) (radius : R) : Set X :=
  {x : X | dist location x < radius}

def closedBall {X : Type u} {R : Type v} [OrderedField R]
    [M : MetricSpace X R] (location : X) (radius : R) : Set X :=
  {x : X | dist location x ≤ radius}

scoped notation "B[" M "](" a ", " r ")" => openBall (M := M) a r
scoped notation "B̄[" M "](" a ", " r ")" => closedBall (M := M) a r

lemma mem_openBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x y : X} {ε : R} :
    y ∈ B[M](x, ε) ↔ dist y x < ε := by
  constructor
  . --
    intro hyopen
    rw [openBall] at hyopen
    rw [Set.mem_setOf_iff] at hyopen
    rw [M.dist_comm]
    exact hyopen
  . --
    intro hdist
    rw [openBall]
    rw [M.dist_comm] at hdist
    exact hdist

lemma mem_openBall' {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x y : X} {ε : R} :
    y ∈ B[M](x, ε) ↔ dist x y < ε := by
  constructor
  . --
    intro hy
    rw [openBall] at hy
    exact hy
  . --
    intro hdist
    rw [openBall]
    exact hdist

lemma center_mem_openBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x : X} {ε : R} :
    x ∈ B[M](x, ε) ↔ 0 < ε := by
  constructor
  . --
    intro hx
    rw [mem_openBall] at hx
    rw [M.dist_self] at hx
    exact hx
  . --
    intro heps
    rw [mem_openBall]
    rw [M.dist_self]
    exact heps

lemma openBall_eq_empty {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x : X} {ε : R} :
    B[M](x, ε) = ∅ ↔ ε ≤ 0 := by
  constructor
  . --
    intro hopen
    apply le_of_not_gt  -- gets contradiction
    intro hpos
    have hx : x ∈ B[M](x, ε) := center_mem_openBall.mpr hpos --<-- this is eps route
    -- next step is cool
    -- it subst the openBall = 0, for the regular open ball
    rw [hopen] at hx
    exact hx
  . --
    intro heps
    --have hx : x ≠ ∅ :=
    have hsplit := lt_or_eq_of_le heps
    cases hsplit with
    | inl hneg =>
      apply Set.ext
      intro y
      constructor
      . intro hy
        rw [mem_openBall] at hy
        have hzero : dist y x < 0 := lt_trans hy hneg
        exact (not_lt_of_ge (M.dist_nonneg y x)) hzero
      . intro hy
        exact False.elim (Set.notMem_empty hy)
    | inr heq =>
      apply Set.ext
      intro y
      constructor
      . intro hy
        rw [mem_openBall] at hy
        rw [heq] at hy
        exact (not_lt_of_ge (M.dist_nonneg y x)) hy
      . intro hy
        exact False.elim (Set.notMem_empty hy)

lemma nonempty_openBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x : X} {ε : R} :
    (B[M](x, ε)).Nonempty ↔ 0 < ε := by
  constructor
  . --
    intro hop
    rw [Set.Nonempty] at hop
    obtain ⟨y, hy⟩ := hop
    have hdist : dist x y < ε := mem_openBall'.mp hy
    exact lt_of_le_of_lt (M.dist_nonneg x y) hdist
  · intro heppos
    rw [Set.Nonempty]
    exact ⟨x, center_mem_openBall.mpr heppos⟩

lemma mem_closedBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x y : X} {ε : R} :
    y ∈ B̄[M](x, ε) ↔ dist y x ≤ ε := by

  sorry

lemma mem_closedBall' {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x y : X} {ε : R} :
    y ∈ B̄[M](x, ε) ↔ dist x y ≤ ε := by
  sorry

lemma center_mem_closedBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x : X} {ε : R} :
    x ∈ B̄[M](x, ε) ↔ 0 ≤ ε := by
  sorry

lemma closedBall_eq_empty {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x : X} {ε : R} :
    B̄[M](x, ε) = ∅ ↔ ε < 0 := by
  sorry

lemma nonempty_closedBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x : X} {ε : R} :
    (B̄[M](x, ε)).Nonempty ↔ 0 ≤ ε := by
  sorry

/-- An open ball fits inside another when the center distance plus its radius
is at most the outer radius. -/
lemma openBall_subset_openBall_of_dist_add_le {X : Type u} {R : Type v}
    [OrderedField R] [M : MetricSpace X R] {x y : X} {δ r : R}
    (h : dist x y + δ ≤ r) : B[M](y, δ) ⊆ B[M](x, r) := by
  sorry

/-- At a point inside an open ball, the remaining radius gives a ball inside it. -/
lemma openBall_interior_radial_gap {X : Type u} {R : Type v}
    [OrderedField R] [M : MetricSpace X R] {x y : X} {r : R}
    (hy : y ∈ B[M](x, r)) :
    0 < r - dist x y ∧ B[M](y, r - dist x y) ⊆ B[M](x, r) := by
  sorry

/-- At a point outside a closed ball, the excess distance gives a ball in its complement. -/
lemma closedBall_exterior_radial_gap {X : Type u} {R : Type v}
    [OrderedField R] [M : MetricSpace X R] {x y : X} {r : R}
    (hy : y ∉ B̄[M](x, r)) :
    0 < dist x y - r ∧ B[M](y, dist x y - r) ⊆ (B̄[M](x, r))ᶜ := by
  sorry

lemma isOpen_openBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    (x : X) (r : R) : TopologicalSpace.IsOpen (B[M](x, r)) := by
  sorry

lemma isClosed_closedBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    (x : X) (r : R) : TopologicalSpace.IsClosed (B̄[M](x, r)) := by
  sorry

lemma mem_interior_iff_openBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {S : Set X} {x : X} :
    x ∈ TopologicalSpace.interior S ↔ ∃ ε : R, 0 < ε ∧ B[M](x, ε) ⊆ S := by
  sorry

lemma mem_exterior_iff_openBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {S : Set X} {x : X} :
    x ∈ TopologicalSpace.exterior S ↔ ∃ ε : R, 0 < ε ∧ B[M](x, ε) ⊆ Sᶜ := by
  sorry

lemma mem_boundary_iff_openBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {S : Set X} {x : X} :
    x ∈ TopologicalSpace.boundary S ↔ ∀ ε : R, 0 < ε →
      (B[M](x, ε) ∩ S).Nonempty ∧ (B[M](x, ε) ∩ Sᶜ).Nonempty := by
  sorry

lemma mem_closure_iff_openBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {S : Set X} {x : X} :
    x ∈ TopologicalSpace.closure S ↔ ∀ ε : R, 0 < ε → (B[M](x, ε) ∩ S).Nonempty := by
  sorry

/-- Half the distance between distinct centers gives a positive radius with disjoint open balls. -/
lemma disjoint_openBalls_half_dist {X : Type u} {R : Type v} [OrderedField R]
    [M : MetricSpace X R] {x y : X} (hxy : x ≠ y) :
    let r := dist x y / 2
    0 < r ∧ Set.Disjoint (B[M](x, r)) (B[M](y, r)) := by
  sorry

lemma closure_openBall_subset_closedBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    (x : X) (r : R) :
    TopologicalSpace.closure (B[M](x, r)) ⊆ B̄[M](x, r) := by
  sorry

lemma openBall_eq_iUnion_closedBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    (x : X) (r : R) :
    B[M](x, r) = Set.iUnion (fun s : {s : R // 0 < s ∧ s < r} => B̄[M](x, s.val)) := by
  sorry

lemma closedBall_eq_iInter_openBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    (x : X) (r : R) :
    B̄[M](x, r) = Set.iInter (fun ε : {ε : R // 0 < ε} => B[M](x, r + ε.val)) := by
  sorry

-- The closed unit ball on the real line is the interval [-1, 1].
example {F : Type u} [Aim.CompleteOrderedField F] : Aim.Set F :=
  @Aim.closedBall F F _ Aim.MetricSpaces.RealLine 0 1


end Aim
