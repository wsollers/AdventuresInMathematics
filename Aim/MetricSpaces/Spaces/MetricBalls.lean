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

-- The closed unit ball on the real line is the interval [-1, 1].
example {F : Type u} [Aim.CompleteOrderedField F] : Aim.Set F :=
  @Aim.closedBall F F _ Aim.MetricSpaces.RealLine 0 1


end Aim
