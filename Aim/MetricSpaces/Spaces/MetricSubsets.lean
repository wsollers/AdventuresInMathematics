/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.MetricSpaces.Spaces.MetricBalls

/-!
# Subsets of a metric space

Statements about a subset of a metric space that are made with the
distance.

Diameter and distance between sets are specified by order bounds. A diameter
is zero for the empty set; for an unbounded set there is no field-valued
diameter. Point-to-set distance is the singleton case of set-to-set distance.

Throughout, `X` is the set of points of a metric space with distances in
`R`, `S` and `T` are subsets of `X`, `U` is an open subset, and `x` and `y`
are elements of `X`.

The order of the material is to follow Sutherland, *Introduction to Metric
and Topological Spaces*, chapter 5.
-/

namespace Aim

universe u v

variable {X : Type u} {R : Type v} [SetModel X] [SetModel (Set X)] [SetModel R]

namespace MetricSpace

/-- Distances realized by pairs from the two sets. -/
def pairDistances [OrderedField R] [M : MetricSpace X R]
    (S T : Set X) : Set R :=
  {r : R | ∃ x ∈ S, ∃ y ∈ T, r = dist x y}

/-- A single bound controls every pair of points, including vacuously for the empty set. -/
def IsBounded [OrderedField R] [M : MetricSpace X R] (S : Set X) : Prop :=
  BddAbove (pairDistances S S)

/-- Diameter zero for the empty set; otherwise the supremum of the pairwise distances. -/
def IsDiam [OrderedField R] [M : MetricSpace X R] (S : Set X) (d : R) : Prop :=
  (S = ∅ ∧ d = 0) ∨ (S.Nonempty ∧ IsLUB (pairDistances S S) d)

/-- Infimum descriptions permit distances to be used before choosing a supremum operation. -/
def IsSetDistance [OrderedField R] [M : MetricSpace X R]
    (S T : Set X) (d : R) : Prop :=
  IsGLB (pairDistances S T) d

def IsPointDistance [OrderedField R] [M : MetricSpace X R]
    (x : X) (S : Set X) (d : R) : Prop :=
  IsSetDistance ({x} : Set X) S d

lemma exists_isDiam [CompleteOrderedField R] [M : MetricSpace X R]
    {S : Set X} (hS : IsBounded S) :
    ∃ d : R, IsDiam S d := by
  sorry

lemma isDiam_mono [OrderedField R] [M : MetricSpace X R]
    {S T : Set X} {a b : R} (h : S ⊆ T) (ha : IsDiam S a) (hb : IsDiam T b) :
    a ≤ b := by

  sorry

lemma isDiam_closure_iff [OrderedField R] [M : MetricSpace X R]
    (S : Set X) (d : R) :
    IsDiam (TopologicalSpace.closure S) d ↔ IsDiam S d := by
  sorry

lemma isBounded_fin_iUnion [OrderedField R] [M : MetricSpace X R]
    {n : Nat} (F : Fin n → Set X) (hF : ∀ i, IsBounded (F i)) :
    IsBounded (Set.iUnion F) := by
  sorry

lemma isDiam_union_le_add [OrderedField R] [M : MetricSpace X R]
    {S T : Set X} {a b c : R} (h : (S ∩ T).Nonempty)
    (ha : IsDiam S a) (hb : IsDiam T b) (hc : IsDiam (S ∪ T) c) :
    c ≤ a + b := by
  sorry

lemma isBounded_iff_forall_center [OrderedField R] [M : MetricSpace X R]
    (S : Set X) :
    IsBounded S ↔ ∀ x : X, ∃ r : R, 0 < r ∧ S ⊆ openBall x r := by
  sorry

lemma isBounded_closedBall [OrderedField R] [M : MetricSpace X R]
    (x : X) (r : R) :
    IsBounded (closedBall x r) := by
  sorry

lemma isBounded_openBall [OrderedField R] [M : MetricSpace X R]
    (x : X) (r : R) :
    IsBounded (openBall x r) := by
  sorry

lemma diam_bounds_of_balls [OrderedField R] [M : MetricSpace X R]
    (x : X) {r a b : R} (hr : 0 ≤ r)
    (ha : IsDiam (openBall x r) a) (hb : IsDiam (closedBall x r) b) :
    a ≤ b ∧ b ≤ 2 * r := by
  sorry

lemma exists_isSetDistance [CompleteOrderedField R] [M : MetricSpace X R]
    {S T : Set X} (hS : S.Nonempty) (hT : T.Nonempty) :
    ∃ d : R, IsSetDistance S T d := by
  sorry

lemma isPointDistance_zero_iff_mem_closure [OrderedField R] [M : MetricSpace X R]
    (x : X) {S : Set X} (hS : S.Nonempty) :
    IsPointDistance x S 0 ↔ x ∈ TopologicalSpace.closure S := by
  sorry

lemma mem_interior_iff_pos_pointDistance_compl [OrderedField R] [M : MetricSpace X R]
    (x : X) {S : Set X} {d : R} (hS : Sᶜ.Nonempty)
    (hd : IsPointDistance x Sᶜ d) :
    x ∈ TopologicalSpace.interior S ↔ 0 < d := by
  sorry

lemma abs_sub_pointDistance_le [OrderedField R] [M : MetricSpace X R]
    {S : Set X} (hS : S.Nonempty) (x y : X) {a b : R}
    (ha : IsPointDistance x S a) (hb : IsPointDistance y S b) :
    abs (a - b) ≤ dist x y := by
  sorry

noncomputable def setDistance [CompleteOrderedField R]
    [M : MetricSpace X R] (S T : Set X) (hS : S.Nonempty) (hT : T.Nonempty) : R :=
  Classical.choose (exists_isSetDistance hS hT)

lemma setDistance_spec [CompleteOrderedField R]
    [M : MetricSpace X R] (S T : Set X) (hS : S.Nonempty) (hT : T.Nonempty) :
    IsSetDistance S T (setDistance S T hS hT) := by
  sorry

noncomputable def pointDistance [CompleteOrderedField R]
    [M : MetricSpace X R] (x : X) (S : Set X) (hS : S.Nonempty) : R :=
  setDistance ({x} : Set X) S ⟨x, Set.mem_singleton_iff.mpr rfl⟩ hS

end MetricSpace
end Aim
