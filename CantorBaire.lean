import Aim.MetricSpaces.Spaces.MetricSubsets
import Aim.MetricSpaces.Spaces.BundledMetricSpace

/-! # Countable metric constructions, Cantor intersections, and Baire category

Standalone exercises. Index zero denotes the first term; its thickening radius
is one. The real-valued results use the abstract complete ordered field.
Shrinking diameters are expressed by eventual pairwise bounds, so early
sets may be unbounded. -/

namespace Aim

universe u v

namespace BundledMetricSpace

-- Sequences in a metric space. They were moved here from
-- `Aim/MetricSpaces/Spaces/BundledMetricSpace.lean` on 10 December 2026:
-- `Aim/MetricSpaces` states nothing about sequences for now.

variable {F : Type v} [OrderedField F] (M : BundledMetricSpace.{u} F)

def ConvergesTo (a : Nat → M.carrier) (x : M.carrier) : Prop :=
  ∀ ε : F, 0 < ε → ∃ k : Nat, ∀ j, k ≤ j → M.dist (a j) x < ε

/-- Two limits of the same sequence in the same metric space coincide. -/
theorem convergesTo_unique {F : Type v} [OrderedField F] (M : BundledMetricSpace.{u} F)
    {a : Nat → M.carrier} {x y : M.carrier}
    (hx : M.ConvergesTo a x) (hy : M.ConvergesTo a y) : x = y := by
  sorry

def IsCauchy (a : Nat → M.carrier) : Prop :=
  ∀ ε : F, 0 < ε → ∃ k : Nat, ∀ i j, k ≤ i → k ≤ j → M.dist (a i) (a j) < ε

theorem isCauchy_of_convergesTo {a : Nat → M.carrier} {x : M.carrier}
    (h : M.ConvergesTo a x) : M.IsCauchy a := by
  sorry

end BundledMetricSpace

namespace TopologicalSpace

def IsGDelta {X : Type u} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ U : Nat → Set X, (∀ n, IsOpen (U n)) ∧ S = Set.iInter U

def IsFSigma {X : Type u} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ F : Nat → Set X, (∀ n, IsClosed (F n)) ∧ S = Set.iUnion F

def IsDense {X : Type u} [TopologicalSpace X] (S : Set X) : Prop :=
  closure S = Set.univ

def IsNowhereDense {X : Type u} [TopologicalSpace X] (S : Set X) : Prop :=
  interior (closure S) = ∅

/-- Every open cover has a finite subcover. -/
def IsCompact {X : Type u} [TopologicalSpace X] (K : Set X) : Prop :=
  ∀ C : Collection X, (∀ U ∈ C, IsOpen U) → K ⊆ Set.sUnion C →
    ∃ n : Nat, ∃ F : Fin n → Set X, (∀ i, F i ∈ C) ∧ K ⊆ Set.iUnion F

end TopologicalSpace

namespace MetricSpace

/-- The bundle for the given instance, used for its existing sequence API. -/
abbrev asBundle {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R] : BundledMetricSpace R :=
  ⟨X, { dist := M.dist, dist_self := M.dist_self, dist_nonneg := M.dist_nonneg,
        eq_of_dist_eq_zero := M.eq_of_dist_eq_zero, dist_triangle := M.dist_triangle,
        dist_comm := M.dist_comm }⟩

def IsComplete {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R] : Prop :=
  ∀ a : Nat → X, (asBundle (M := M)).IsCauchy a →
    ∃ x : X, (asBundle (M := M)).ConvergesTo a x

def thickening {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R] (S : Set X) (r : R) : Set X :=
  {x : X | ∃ y ∈ S, x ∈ openBall y r}

def reciprocalRadius (R : Type v) [OrderedField R] (n : Nat) : R :=
  1 / ((n : R) + 1)

def IsNested {X : Type u} (F : Nat → Set X) : Prop :=
  ∀ n, F (n + 1) ⊆ F n

def DiametersTendToZero {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R] (F : Nat → Set X) : Prop :=
  ∀ ε : R, 0 < ε → ∃ k : Nat, ∀ n, k ≤ n →
    ∀ x ∈ F n, ∀ y ∈ F n, dist x y < ε

def tailClosure {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R] (a : Nat → X) (k : Nat) : Set X :=
  TopologicalSpace.closure {x : X | ∃ n : Nat, k ≤ n ∧ x = a n}

lemma isOpen_thickening {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    (S : Set X) (r : R) :
    TopologicalSpace.IsOpen (thickening S r) := by
  sorry

lemma mem_thickening_iff {X : Type u} {R : Type v} [CompleteOrderedField R] [M : MetricSpace X R]
    {S : Set X} (hS : S.Nonempty) {x : X} {r d : R} (hd : IsPointDistance x S d) :
    x ∈ thickening S r ↔ d < r := by
  sorry

lemma closed_eq_iInter_thickening {X : Type u} {R : Type v} [CompleteOrderedField R] [M : MetricSpace X R]
    {S : Set X} (hS : TopologicalSpace.IsClosed S) :
    S = Set.iInter (fun n => thickening S (reciprocalRadius R n)) := by
  sorry

lemma isGDelta_of_isClosed {X : Type u} {R : Type v} [CompleteOrderedField R] [M : MetricSpace X R]
    {S : Set X} (hS : TopologicalSpace.IsClosed S) :
    TopologicalSpace.IsGDelta S := by
  sorry

lemma isFSigma_of_isOpen {X : Type u} {R : Type v} [CompleteOrderedField R] [M : MetricSpace X R]
    {U : Set X} (hU : TopologicalSpace.IsOpen U) :
    TopologicalSpace.IsFSigma U := by
  sorry

lemma complete_iff_nested_closed_singleton {X : Type u} {R : Type v} [CompleteOrderedField R] [M : MetricSpace X R] :
    IsComplete (M := M) ↔ ∀ F : Nat → Set X, IsNested F →
      (∀ n, (F n).Nonempty ∧ TopologicalSpace.IsClosed (F n)) →
      DiametersTendToZero F → ∃ x : X, Set.iInter F = ({x} : Set X) := by
  sorry

lemma cauchy_tailClosure {X : Type u} {R : Type v} [CompleteOrderedField R] [M : MetricSpace X R]
    {a : Nat → X} (ha : (asBundle (M := M)).IsCauchy a) :
    IsNested (tailClosure a) ∧ (∀ n, (tailClosure a n).Nonempty ∧
      TopologicalSpace.IsClosed (tailClosure a n)) ∧ DiametersTendToZero (tailClosure a) := by
  sorry

lemma complete_iff_nested_closedBalls {X : Type u} {R : Type v} [CompleteOrderedField R] [M : MetricSpace X R] :
    IsComplete (M := M) ↔ ∀ (a : Nat → X) (r : Nat → R), (∀ n, 0 ≤ r n) →
      (∀ ε : R, 0 < ε → ∃ k : Nat, ∀ n, k ≤ n → r n < ε) →
      IsNested (fun n => closedBall (a n) (r n)) → (Set.iInter (fun n => closedBall (a n) (r n))).Nonempty := by
  sorry

lemma nested_compact_inter_nonempty {X : Type u} {R : Type v} [CompleteOrderedField R] [M : MetricSpace X R]
    {F : Nat → Set X} (hn : IsNested F)
    (hF : ∀ n, (F n).Nonempty ∧ TopologicalSpace.IsCompact (F n)) :
    (Set.iInter F).Nonempty := by
  sorry

lemma baire_iInter_dense {X : Type u} {R : Type v} [CompleteOrderedField R] [M : MetricSpace X R]
    (hc : IsComplete (M := M)) (U : Nat → Set X)
    (hU : ∀ n, TopologicalSpace.IsOpen (U n) ∧ TopologicalSpace.IsDense (U n)) :
    TopologicalSpace.IsDense (Set.iInter U) := by
  sorry

lemma baire_not_countable_union_nowhereDense {X : Type u} {R : Type v} [CompleteOrderedField R] [M : MetricSpace X R]
    [Nonempty X] (hc : IsComplete (M := M)) (F : Nat → Set X)
    (hF : ∀ n, TopologicalSpace.IsNowhereDense (F n)) :
    Set.iUnion F ≠ Set.univ := by
  sorry

lemma compact_attains_pointDistance {X : Type u} {R : Type v} [CompleteOrderedField R] [M : MetricSpace X R]
    {K : Set X} (hk : TopologicalSpace.IsCompact K) (hne : K.Nonempty) (x : X) :
    ∃ y ∈ K, IsPointDistance x K (dist x y) := by
  sorry

lemma closed_compact_positive_distance {X : Type u} {R : Type v} [CompleteOrderedField R] [M : MetricSpace X R]
    {S K : Set X} (hs : TopologicalSpace.IsClosed S) (hk : TopologicalSpace.IsCompact K)
    (hneS : S.Nonempty) (hneK : K.Nonempty) (hd : Set.Disjoint S K) :
    ∃ d : R, IsSetDistance S K d ∧ 0 < d := by
  sorry

lemma countable_open_inter_can_fail {R : Type v} [CompleteOrderedField R] :
    ∃ U : Nat → Set R, (∀ n, TopologicalSpace.IsOpen (U n)) ∧
      ¬ TopologicalSpace.IsOpen (Set.iInter U) := by
  sorry

lemma countable_closed_union_can_fail {R : Type v} [CompleteOrderedField R] :
    ∃ F : Nat → Set R, (∀ n, TopologicalSpace.IsClosed (F n)) ∧
      ¬ TopologicalSpace.IsClosed (Set.iUnion F) := by
  sorry

/-- The closed pieces complementary to the open thickenings of the complement. -/
lemma open_eq_iUnion_closed_cores {X : Type u} {R : Type v} [CompleteOrderedField R]
    [M : MetricSpace X R] {U : Set X} (hU : TopologicalSpace.IsOpen U) :
    U = Set.iUnion (fun n => (thickening Uᶜ (reciprocalRadius R n))ᶜ) := by
  sorry

/-- A closed pair may have distance zero even on the real line. -/
lemma exists_disjoint_closed_zero_distance {R : Type v} [CompleteOrderedField R] :
    ∃ S T : Set R, S.Nonempty ∧ T.Nonempty ∧ TopologicalSpace.IsClosed S ∧
      TopologicalSpace.IsClosed T ∧ Set.Disjoint S T ∧ IsSetDistance S T 0 := by
  sorry

/-- The epsilon-delta consequence of the point-distance inequality. -/
lemma pointDistance_uniform_estimate {X : Type u} {R : Type v} [CompleteOrderedField R]
    [M : MetricSpace X R] {S : Set X} (hS : S.Nonempty) :
    ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ ∀ x y : X, dist x y < δ →
      abs (pointDistance x S hS - pointDistance y S hS) < ε := by
  sorry

/-- A family of closed subsets of a compact set with nonempty finite intersections. -/
lemma compact_finite_intersection_property {X : Type u} [TopologicalSpace X]
    {K : Set X} (hk : TopologicalSpace.IsCompact K) (C : Collection X)
    (hc : ∀ S ∈ C, TopologicalSpace.IsClosed S)
    (hf : ∀ n : Nat, ∀ F : Fin n → Set X, (∀ i, F i ∈ C) →
      (K ∩ Set.iInter F).Nonempty) : (K ∩ Set.sInter C).Nonempty := by
  sorry

end MetricSpace
end Aim
