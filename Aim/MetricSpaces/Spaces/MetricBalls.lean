/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.MetricSpaces.Spaces.MetricSpaces

/-!
# Balls in a metric space

The open ball and the closed ball with center `x` and radius `r` in a
metric space, and the first lemmas about the open ball: when an element
belongs to it, when the center belongs to it, when it is empty and when it
is not. All five are proved.

Notation (15 December 2026): `B(x, ε)` is `openBall x ε` and `B[x, ε]` is
`closedBall x ε`. The center is written first and the radius second, the
order of the arguments of `openBall`. The ε-neighborhood on the real line
(`Aim/Analysis/RealLine/Balls.lean`) is written the other way round,
`V(ε, a)`. Before that date a ball had no notation (10 December 2026).

The statements that followed, about closed balls, a ball inside a ball,
open and closed sets, interior, closure and boundary, were moved on
10 December 2026 to `MetricBallsParked.lean` at the root of the repository,
which the project does not import.

Throughout, `X` is the set of points of a metric space with distances in
`R`, `x` and `y` are elements of `X`, and `r` and `ε` are elements of `R`.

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

/-- `B(x, ε)` is the open ball centered on `x` of radius `ε`: Sutherland,
Definition 5.27, page 51, where it is written with the radius as a
subscript, `B_ε(x)`. The center is first and the radius second.

  B(x, ε)  :=  openBall x ε -/
notation "B(" x ", " ε ")" => openBall x ε

/-- `B[x, ε]` is the closed ball centered on `x` of radius `ε`. The square
brackets mark the closed ball, as they mark the closed interval.

  B[x, ε]  :=  closedBall x ε -/
notation "B[" x ", " ε "]" => closedBall x ε

lemma mem_openBall{X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x y : X} {ε : R} :
    y ∈ openBall x ε ↔ dist y x < ε := by
  constructor
  . -- (⇒) unfold the ball and swap the two points
    intro hy
    rw [openBall] at hy
    rw [Set.mem_setOf_iff] at hy
    rw [M.dist_comm]
    exact hy
  . -- (⇐) swap the two points and fold the ball
    intro hdist
    rw [openBall]
    rw [M.dist_comm] at hdist
    exact hdist

lemma mem_openBall' {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x y : X} {ε : R} :
    y ∈ openBall x ε ↔ dist x y < ε := by
  constructor
  . -- (⇒) unfold the ball
    intro hy
    rw [openBall] at hy
    exact hy
  . -- (⇐) fold the ball
    intro hdist
    rw [openBall]
    exact hdist

lemma center_mem_openBall {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x : X} {ε : R} :
    x ∈ openBall x ε ↔ 0 < ε := by
  constructor
  . -- (⇒) the distance from x to itself is 0
    intro hx
    rw [mem_openBall] at hx
    rw [M.dist_self] at hx
    exact hx
  . -- (⇐) the distance from x to itself is 0
    intro heps
    rw [mem_openBall]
    rw [M.dist_self]
    exact heps

lemma openBall_eq_empty {X : Type u} {R : Type v} [OrderedField R] [M : MetricSpace X R]
    {x : X} {ε : R} :
    openBall x ε = ∅ ↔ ε ≤ 0 := by
  constructor
  . -- (⇒) if 0 < ε the centre would be in the ball
    intro hopen
    apply le_of_not_gt  -- gets contradiction
    intro hpos
    have hx : x ∈ openBall x ε := center_mem_openBall.mpr hpos --<-- this is eps route
    -- next step is cool
    -- it subst the openBall = 0, for the regular open ball
    rw [hopen] at hx
    exact hx
  . -- (⇐) no distance is below ε when ε ≤ 0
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
    (openBall x ε).Nonempty ↔ 0 < ε := by
  constructor
  . -- (⇒) a point of the ball has distance below ε
    intro hne
    rw [Set.Nonempty] at hne
    obtain ⟨y, hy⟩ := hne
    have hdist : dist x y < ε := mem_openBall'.mp hy
    exact lt_of_le_of_lt (M.dist_nonneg x y) hdist
  · intro heppos
    rw [Set.Nonempty]
    exact ⟨x, center_mem_openBall.mpr heppos⟩

end Aim
