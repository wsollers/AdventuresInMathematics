import Aim.MetricSpaces.Spaces.MetricSubsets

/-!
# Fit check: one subset of a metric space, from ball to diameter

Asked for on 10 December 2026: "make a subset of a metric space containing
open ball that is bounded and has a lub. To ensure it all fits together."

The subset is the closed ball `closedBall x r` with `0 < r`.

1. It contains the open ball `openBall x r`.
2. It is bounded: `r + r` is an upper bound of its pair distances.
3. Its pair distances have a least upper bound, so it has a diameter.

Parts 1 and 2 hold over an ordered field. Part 3 uses completeness, and it
is the only place that does. `MetricFit.fit` states all three for one set.

The second half does the same on the real line, for the closed ball with
center `0` and radius `1`. There the least upper bound is found by hand: it
is `1 + 1`, the distance from `-1` to `1`. No completeness is used.

The third part, asked for the same day ("Prove that there exists a furthest
point in the outer set to the inner set"), is on the real line too: an
element of the closed ball whose distance to the open ball is at least that
of every other element. It exists because every element of the closed ball
is at distance `0` from the open ball, `1` and `-1` included. In a metric
space in general the statement is false; see notes Q106.

The fourth part, also asked for that day ("Prove 1/n is cauchy and converges
in metric space R"): convergence and Cauchy sequences are defined here, for
this file only, on the class `MetricSpace`. A convergent sequence is a
Cauchy sequence in any metric space; every element of a complete ordered
field is below a natural number; so `1 / n` converges to `0` and is a
Cauchy sequence. The value of `1 / 0` plays no part: only the terms from
some index on are looked at.

This file is imported by nothing. Compile it with
`lake env lean tests/MetricFit.lean`.

Every proof here is complete. What the results rest on is printed at the
end: `fit` rests on no open proof; the real-line results rest on the open
proofs under the real line (the five laws of the absolute-value metric, the
real line's topology, `add_nonneg`, `zero_le_one`), and the furthest element
also on eleven open lemmas about order, halves and the absolute value.
-/

open Aim
open Aim.MetricSpace

universe u v

namespace MetricFit

-- ## Any metric space

-- 1. The closed ball contains the open ball.
theorem openBall_subset_closedBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    (x : X) (r : R) :
    openBall x r ⊆ closedBall x r := by
  rw [Set.subset_def]
  intro y hy
  have hlt : dist x y < r := mem_openBall'.mp hy
  rw [closedBall, Set.mem_setOf_iff]
  exact le_of_lt hlt

-- 2. `r + r` is an upper bound of the pair distances of the closed ball.
theorem add_self_mem_upperBounds_pairDistances_closedBall
    {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    (x : X) (r : R) :
    r + r ∈ upperBounds (pairDistances (closedBall x r) (closedBall x r)) := by
  rw [upperBounds, Set.mem_setOf_iff]
  intro d hd
  rw [pairDistances, Set.mem_setOf_iff] at hd
  obtain ⟨y, hy, z, hz, hdyz⟩ := hd
  rw [closedBall, Set.mem_setOf_iff] at hy hz
  rw [hdyz]
  have htri : dist y z ≤ dist y x + dist x z := M.dist_triangle y x z
  rw [M.dist_comm y x] at htri
  exact le_trans htri (add_le_add hy hz)

-- 2. The closed ball is bounded.
theorem isBounded_closedBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    (x : X) (r : R) :
    IsBounded (closedBall x r) := by
  rw [IsBounded, BddAbove]
  exact ⟨r + r, add_self_mem_upperBounds_pairDistances_closedBall x r⟩

-- The closed ball is not empty: it contains its center.
theorem center_mem_closedBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x : X} {r : R} (hr : 0 < r) :
    x ∈ closedBall x r := by
  rw [closedBall, Set.mem_setOf_iff, M.dist_self]
  exact le_of_lt hr

-- 3. The pair distances of the closed ball have a least upper bound.
theorem exists_isLUB_pairDistances_closedBall
    {X : Type u} {R : Type v} [CompleteOrderedField R] [M : MetricSpace X R]
    (x : X) {r : R} (hr : 0 < r) :
    ∃ d : R, IsLUB (pairDistances (closedBall x r) (closedBall x r)) d := by
  apply IsOrderComplete.exists_isLeastUpperBound
  · -- a pair distance exists: the distance from the center to itself
    refine ⟨dist x x, ?_⟩
    rw [pairDistances, Set.mem_setOf_iff]
    exact ⟨x, center_mem_closedBall hr, x, center_mem_closedBall hr, rfl⟩
  · -- an upper bound exists
    exact ⟨r + r, mem_upperBounds_iff.mp (add_self_mem_upperBounds_pairDistances_closedBall x r)⟩

-- 3. So the closed ball has a diameter, and the diameter is at most `r + r`.
theorem exists_isDiam_closedBall
    {X : Type u} {R : Type v} [CompleteOrderedField R] [M : MetricSpace X R]
    (x : X) {r : R} (hr : 0 < r) :
    ∃ d : R, IsDiam (closedBall x r) d ∧ d ≤ r + r := by
  obtain ⟨d, hd⟩ := exists_isLUB_pairDistances_closedBall x hr
  refine ⟨d, ?_, ?_⟩
  · rw [IsDiam]
    right
    exact ⟨⟨x, center_mem_closedBall hr⟩, hd⟩
  · exact hd.le_of_mem_upperBounds (add_self_mem_upperBounds_pairDistances_closedBall x r)

-- All of it at once, for one subset `S`.
theorem fit {X : Type u} {R : Type v} [CompleteOrderedField R] [M : MetricSpace X R]
    (x : X) {r : R} (hr : 0 < r) :
    ∃ S : Set X, openBall x r ⊆ S ∧ IsBounded S ∧ ∃ d : R, IsDiam S d := by
  obtain ⟨d, hd, _⟩ := exists_isDiam_closedBall x hr
  exact ⟨closedBall x r, openBall_subset_closedBall x r, isBounded_closedBall x r, d, hd⟩

-- ## The real line

-- On the real line the distance is `abs (x - y)`.
theorem dist_eq_abs_sub {R : Type u} [OrderedField R] (x y : R) :
    dist x y = abs (x - y) := by
  rfl

theorem abs_one {R : Type u} [OrderedField R] : abs (1 : R) = 1 := by
  exact abs_of_nonneg zero_le_one

-- `1` is in the closed ball with center `0` and radius `1`.
theorem one_mem_closedBall_zero_one {R : Type u} [OrderedField R] :
    (1 : R) ∈ closedBall (0 : R) 1 := by
  rw [closedBall, Set.mem_setOf_iff, dist_eq_abs_sub, sub_eq_add_neg, zero_add, abs_neg, abs_one]
  exact le_refl (1 : R)

-- `-1` is in the closed ball with center `0` and radius `1`.
theorem neg_one_mem_closedBall_zero_one {R : Type u} [OrderedField R] :
    (-1 : R) ∈ closedBall (0 : R) 1 := by
  rw [closedBall, Set.mem_setOf_iff, dist_eq_abs_sub, sub_eq_add_neg, zero_add, abs_neg, abs_neg,
    abs_one]
  exact le_refl (1 : R)

-- The distance from `-1` to `1` is `1 + 1`.
theorem dist_neg_one_one {R : Type u} [OrderedField R] :
    dist (-1 : R) 1 = 1 + 1 := by
  rw [dist_eq_abs_sub, sub_eq_add_neg, ← neg_add_rev, abs_neg]
  exact abs_of_nonneg (add_nonneg zero_le_one zero_le_one)

-- The least upper bound of the pair distances of that closed ball is `1 + 1`.
theorem isLUB_pairDistances_closedBall_zero_one {R : Type u} [OrderedField R] :
    IsLUB (pairDistances (closedBall (0 : R) 1) (closedBall (0 : R) 1)) (1 + 1) := by
  constructor
  · -- `1 + 1` is an upper bound: the general statement, with center `0` and radius `1`
    exact add_self_mem_upperBounds_pairDistances_closedBall (0 : R) 1
  · -- every upper bound is at least the distance from `-1` to `1`
    intro b hb
    rw [upperBounds, Set.mem_setOf_iff] at hb
    apply hb
    rw [pairDistances, Set.mem_setOf_iff]
    exact ⟨-1, neg_one_mem_closedBall_zero_one, 1, one_mem_closedBall_zero_one,
      dist_neg_one_one.symm⟩

-- So the diameter of that closed ball is `1 + 1`. No completeness is used: the bound is attained.
theorem isDiam_closedBall_zero_one {R : Type u} [OrderedField R] :
    IsDiam (closedBall (0 : R) 1) (1 + 1) := by
  rw [IsDiam]
  right
  exact ⟨⟨1, one_mem_closedBall_zero_one⟩, isLUB_pairDistances_closedBall_zero_one⟩

-- ## A furthest element of the closed ball from the open ball, on the real line

-- On the real line the distance from `0` to `y` is `abs y`.
theorem dist_zero_eq_abs {R : Type u} [OrderedField R] (y : R) :
    dist (0 : R) y = abs y := by
  rw [dist_eq_abs_sub, sub_eq_add_neg, zero_add, abs_neg]

-- Within every positive distance of an element of the closed ball there is
-- an element of the open ball.
theorem exists_mem_openBall_dist_lt {R : Type u} [OrderedField R] {y b : R}
    (hy : y ∈ closedBall (0 : R) 1) (hb : 0 < b) :
    ∃ z : R, z ∈ openBall (0 : R) 1 ∧ dist y z < b := by
  rw [closedBall, Set.mem_setOf_iff, dist_zero_eq_abs] at hy
  -- `y` lies between `-1` and `1`
  have hyle : y ≤ 1 := le_trans (le_abs_self y) hy
  have hnegle : -y ≤ 1 := le_trans (neg_le_abs_self y) hy
  have hley : -1 ≤ y := by
    have h := neg_le_neg hnegle
    rw [neg_neg] at h
    exact h
  -- the intervals `(-1, 1)` and `(y - b, y + b)` overlap
  have h1 : (-1 : R) < 1 := neg_lt_self zero_lt_one
  have h2 : (-1 : R) < y + b := lt_of_le_of_lt hley (lt_add_of_pos_right y hb)
  have h3 : y - b < 1 := by
    apply sub_lt_iff_lt_add.mpr
    exact lt_of_le_of_lt hyle (lt_add_of_pos_right 1 hb)
  have h4 : y - b < y + b := by
    apply sub_lt_iff_lt_add.mpr
    exact lt_trans (lt_add_of_pos_right y hb) (lt_add_of_pos_right (y + b) hb)
  have hlohi : max (-1) (y - b) < min 1 (y + b) := max_lt (lt_min h1 h2) (lt_min h3 h4)
  -- take `z` in the overlap
  obtain ⟨z, hlo, hhi⟩ : ∃ z : R, max (-1) (y - b) < z ∧ z < min 1 (y + b) :=
    ⟨_, midpoint_between hlohi⟩
  have hz1 : -1 < z := lt_of_le_of_lt (le_max_left (-1) (y - b)) hlo
  have hz2 : y - b < z := lt_of_le_of_lt (le_max_right (-1) (y - b)) hlo
  have hz3 : z < 1 := lt_of_lt_of_le hhi (min_le_left 1 (y + b))
  have hz4 : z < y + b := lt_of_lt_of_le hhi (min_le_right 1 (y + b))
  refine ⟨z, ?_, ?_⟩
  · -- `z` is in the open ball
    apply mem_openBall'.mpr
    rw [dist_zero_eq_abs]
    exact abs_lt_iff.mpr ⟨hz1, hz3⟩
  · -- `z` is within `b` of `y`
    rw [dist_eq_abs_sub]
    exact abs_sub_lt_iff.mpr ⟨sub_lt_iff_lt_add.mpr hz4, sub_lt_iff_lt_add.mp hz2⟩

-- Every element of the closed ball is at distance `0` from the open ball.
theorem isPointDistance_openBall_zero_one {R : Type u} [OrderedField R] {y : R}
    (hy : y ∈ closedBall (0 : R) 1) :
    IsPointDistance y (openBall (0 : R) 1) 0 := by
  rw [IsPointDistance, IsSetDistance, IsGLB, IsGreatest]
  constructor
  · -- `0` is a lower bound of the distances
    rw [lowerBounds, Set.mem_setOf_iff]
    intro d hd
    rw [pairDistances, Set.mem_setOf_iff] at hd
    obtain ⟨u, _, z, _, hduz⟩ := hd
    rw [hduz]
    exact MetricSpace.dist_nonneg u z
  · -- no positive number is a lower bound
    rw [upperBounds, Set.mem_setOf_iff]
    intro b hbmem
    rw [lowerBounds, Set.mem_setOf_iff] at hbmem
    apply le_of_not_gt
    intro hbpos
    obtain ⟨z, hz, hdist⟩ := exists_mem_openBall_dist_lt hy hbpos
    have hble : b ≤ dist y z := by
      apply hbmem
      rw [pairDistances, Set.mem_setOf_iff]
      exact ⟨y, Set.mem_singleton_iff.mpr rfl, z, hz, rfl⟩
    exact not_lt_of_ge hble hdist

-- `1` is not in the open ball.
theorem one_notMem_openBall_zero_one {R : Type u} [OrderedField R] :
    (1 : R) ∉ openBall (0 : R) 1 := by
  intro h
  have hlt : dist (0 : R) 1 < 1 := mem_openBall'.mp h
  rw [dist_zero_eq_abs, abs_one] at hlt
  exact lt_irrefl (1 : R) hlt

-- A furthest element exists: an element `y` of the closed ball whose
-- distance `d` to the open ball is at least that of every element of the
-- closed ball.
theorem exists_furthest_closedBall_openBall {R : Type u} [OrderedField R] :
    ∃ y : R, y ∈ closedBall (0 : R) 1 ∧ ∃ d : R, IsPointDistance y (openBall (0 : R) 1) d ∧
      ∀ w : R, w ∈ closedBall (0 : R) 1 → ∀ e : R, IsPointDistance w (openBall (0 : R) 1) e →
        e ≤ d := by
  refine ⟨1, one_mem_closedBall_zero_one, 0,
    isPointDistance_openBall_zero_one one_mem_closedBall_zero_one, ?_⟩
  intro w hw e he
  have hzero : IsGLB (pairDistances ({w} : Set R) (openBall (0 : R) 1)) 0 :=
    isPointDistance_openBall_zero_one hw
  exact hzero.ge_of_mem_lowerBounds he.mem_lowerBounds

-- ## A sequence: `1 / n` converges and is a Cauchy sequence, on the real line

/-- The sequence `a` converges to `x`. -/
def ConvergesTo {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    (a : Nat → X) (x : X) : Prop :=
  ∀ ε : R, 0 < ε → ∃ k : Nat, ∀ j : Nat, k ≤ j → dist (a j) x < ε

/-- The sequence `a` is a Cauchy sequence. -/
def IsCauchy {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    (a : Nat → X) : Prop :=
  ∀ ε : R, 0 < ε → ∃ k : Nat, ∀ i j : Nat, k ≤ i → k ≤ j → dist (a i) (a j) < ε

-- In any metric space a convergent sequence is a Cauchy sequence.
theorem isCauchy_of_convergesTo {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {a : Nat → X} {x : X} (h : ConvergesTo a x) :
    IsCauchy a := by
  rw [IsCauchy]
  rw [ConvergesTo] at h
  intro ε hε
  obtain ⟨k, hk⟩ := h (ε / 2) (half_pos hε)
  refine ⟨k, ?_⟩
  intro i j hki hkj
  have hi : dist (a i) x < ε / 2 := hk i hki
  have hj : dist (a j) x < ε / 2 := hk j hkj
  rw [M.dist_comm (a j) x] at hj
  have htri : dist (a i) (a j) ≤ dist (a i) x + dist x (a j) := M.dist_triangle (a i) x (a j)
  have hsum : dist (a i) x + dist x (a j) < ε / 2 + ε / 2 := add_lt_add hi hj
  rw [add_halves] at hsum
  exact lt_of_le_of_lt htri hsum

-- The natural numbers keep their order inside an ordered field.
theorem natCast_le_natCast {R : Type u} [OrderedField R] {m n : Nat} (h : m ≤ n) :
    (m : R) ≤ (n : R) := by
  induction h with
  | refl => exact le_refl (m : R)
  | step _ ih =>
    rw [leanNatCast_add_one]
    exact le_trans ih (le_of_lt (lt_add_one _))

-- The Archimedean property, from completeness: every element of a complete
-- ordered field is below some natural number.
theorem exists_nat_gt {R : Type u} [CompleteOrderedField R] (x : R) :
    ∃ n : Nat, x < (n : R) := by
  apply Classical.byContradiction
  intro hnot
  -- then `x` is an upper bound of the natural numbers
  have hbound : ∀ n : Nat, (n : R) ≤ x := by
    intro n
    apply le_of_not_gt
    intro hlt
    exact hnot ⟨n, hlt⟩
  -- so the natural numbers have a least upper bound `s`
  have hexists : ∃ s : R, IsLeastUpperBound {r : R | ∃ n : Nat, r = (n : R)} s := by
    apply IsOrderComplete.exists_isLeastUpperBound
    · exact ⟨((0 : Nat) : R), Set.mem_setOf_iff.mpr ⟨0, rfl⟩⟩
    · refine ⟨x, ?_⟩
      intro r hr
      rw [Set.mem_setOf_iff] at hr
      obtain ⟨n, hrn⟩ := hr
      rw [hrn]
      exact hbound n
  obtain ⟨s, hs⟩ := hexists
  -- `s - 1` is an upper bound too, because `n + 1` is a natural number
  have hsub : s - 1 ∈ upperBounds {r : R | ∃ n : Nat, r = (n : R)} := by
    rw [upperBounds, Set.mem_setOf_iff]
    intro r hr
    rw [Set.mem_setOf_iff] at hr
    obtain ⟨n, hrn⟩ := hr
    rw [hrn]
    have hsucc : ((n + 1 : Nat) : R) ≤ s := by
      apply hs.mem_upperBounds
      rw [Set.mem_setOf_iff]
      exact ⟨n + 1, rfl⟩
    rw [leanNatCast_add_one] at hsucc
    apply le_of_add_le_add_right (c := 1)
    rw [sub_add_cancel_right]
    exact hsucc
  -- but `s - 1 < s`
  have hle : s ≤ s - 1 := hs.le_of_mem_upperBounds hsub
  have hlt : s - 1 < s := sub_lt_iff_lt_add.mpr (lt_add_one s)
  exact not_lt_of_ge hle hlt

-- `1 / n` converges to `0` on the real line.
theorem convergesTo_one_div {R : Type u} [CompleteOrderedField R] :
    ConvergesTo (fun n : Nat => 1 / (n : R)) (0 : R) := by
  rw [ConvergesTo]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  refine ⟨k, ?_⟩
  intro j hkj
  -- `1 / ε < j`, so `j` is positive
  have hinvpos : 0 < 1 / ε := div_pos zero_lt_one hε
  have hj : 1 / ε < (j : R) := lt_of_lt_of_le hk (natCast_le_natCast hkj)
  have hjpos : 0 < (j : R) := lt_trans hinvpos hj
  -- turn `1 / ε < j` into `1 / j < ε`
  have hmul : 1 < (j : R) * ε := (div_lt_iff₀ hε).mp hj
  rw [IsMulComm.mul_comm (j : R) ε] at hmul
  have hlt : 1 / (j : R) < ε := (div_lt_iff₀ hjpos).mpr hmul
  -- the distance from `1 / j` to `0` is `1 / j`
  show dist (1 / (j : R)) 0 < ε
  rw [dist_eq_abs_sub, sub_eq_add_neg, neg_zero, add_zero,
    abs_of_nonneg (le_of_lt (div_pos zero_lt_one hjpos))]
  exact hlt

-- `1 / n` is a Cauchy sequence on the real line.
theorem isCauchy_one_div {R : Type u} [CompleteOrderedField R] :
    IsCauchy (fun n : Nat => 1 / (n : R)) := by
  exact isCauchy_of_convergesTo convergesTo_one_div

end MetricFit

#print axioms MetricFit.fit
#print axioms MetricFit.isDiam_closedBall_zero_one
#print axioms MetricFit.exists_furthest_closedBall_openBall
#print axioms MetricFit.isCauchy_one_div
