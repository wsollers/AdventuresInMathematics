/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/

import Aim.OrderTheory.Orders.PartialOrder
import Aim.OrderTheory.Bounds.Bounds
import Aim.Relations.Functions.Interface.Function
import Aim.SetTheory.Finite
import Aim.OrderTheory.ClosureSystem

/-!
# Complete lattices

Ganter and Wille, chapter 0, Definitions 6, 10 and 11. Suprema and infima
are specified by the project's bound predicates, including for the empty set.
-/

namespace Aim

universe u v

/-- **Definition 10**: A Complete Lattice is a poset equipped with arbitrary
    infima `sInf` and suprema `sSup` for every subset `S : Set L`. -/
class CompleteLattice (L : Type u) extends PartialOrder L where
    sSup : Set L → L
    sInf : Set L → L
    isSup_sSup : ∀ S : Set L, IsLUB S (sSup S)
    isInf_sInf : ∀ S : Set L, IsGLB S (sInf S)

/-- **Proposition 1 (Completeness Criterion)**: Any poset `P` in which every subset `S`
    possesses an infimum `sInf S` is a complete lattice, with
    `sSup S := sInf { u | IsUpperBound S u }`. -/
@[reducible] def completeLatticeOfInf {P : Type u} [PartialOrder P]
    (sInf : (S : Set P) → P)
    (isInf_sInf : ∀ S : Set P, IsGLB S (sInf S)) : CompleteLattice P where
    sInf := sInf
    isInf_sInf := isInf_sInf
    sSup S := sInf (upperBounds S)
    isSup_sSup _ := by sorry

/-- Definition 3. There is no element strictly between a lower and an upper neighbour. -/
def IsLowerNeighbour {P : Type u} [LT P] (x y : P) : Prop :=
    x < y ∧ ¬ ∃ z, x < z ∧ z < y

/-- Definition 6. The map preserves and reflects comparison. -/
def IsOrderEmbedding {P : Type u} {Q : Type v} [LE P] [LE Q] (f : P → Q) : Prop :=
    ∀ x y, x ≤ y ↔ f x ≤ f y

/-- Definition 7. Order on a product of any indexed family of ordered carriers. -/
def ProductOrderLE {I : Type v} {P : I → Type u} [∀ i, LE (P i)] (x y : (i : I) → P i) : Prop :=
    ∀ i, x i ≤ y i

/-- Definition 8. In a disjoint sum, two elements must lie in the same summand. -/
def CardinalSumLE {I : Type v} {P : I → Type u} [∀ i, LE (P i)] (x y : Sigma P) : Prop :=
    ∃ h : x.1 = y.1, (h ▸ x.2) ≤ y.2

/-- Definition 10. Pairwise existence of meet and join in a partial order. -/
def IsLattice (P : Type u) [PartialOrder P] : Prop :=
    ∀ x y : P, (∃ a, IsGLB {x, y} a) ∧ (∃ b, IsLUB {x, y} b)

/-- Definition 6. A surjection preserving and reflecting order between partial orders
is an order isomorphism (antisymmetry gives injectivity). -/
def OrderIsomorphic (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q] : Prop :=
    ∃ f : P → Q, (∀ y, ∃ x, f x = y) ∧ IsOrderEmbedding f

namespace CompleteLattice

variable {L : Type u} [CompleteLattice L]

/-- Definition 11. Every element is a join of members of the given set. -/
def IsSupremumDense (S : Set L) : Prop :=
    ∀ x : L, ∃ T : Set L, T ⊆ S ∧ IsLUB T x

/-- Definition 11, in the dual order. -/
def IsInfimumDense (S : Set L) : Prop :=
    ∀ x : L, ∃ T : Set L, T ⊆ S ∧ IsGLB T x

/-- Definition 11. The join of all strictly smaller elements misses `x`. -/
def IsJoinIrreducible (x : L) : Prop :=
    x ≠ sSup {y | y < x}

/-- Definition 11. The meet of all strictly larger elements misses `x`. -/
def IsMeetIrreducible (x : L) : Prop :=
    x ≠ sInf {y | x < y}

/-- Proposition 2. A unique neighbour detects irreducibility in a finite lattice. -/
theorem irreducible_iff_unique_neighbour (hL : (Set.univ : Set L).Finite) (x : L) :
    (IsJoinIrreducible x ↔ ∃ y, IsLowerNeighbour y x ∧ ∀ z, IsLowerNeighbour z x → z = y) ∧
    (IsMeetIrreducible x ↔ ∃ y, IsLowerNeighbour x y ∧ ∀ z, IsLowerNeighbour x z → z = y) := by
    sorry

theorem irreducibles_subset_dense {S : Set L} :
    (IsSupremumDense S → {x | IsJoinIrreducible x} ⊆ S) ∧
    (IsInfimumDense S → {x | IsMeetIrreducible x} ⊆ S) := by
    sorry

theorem irreducibles_dense_of_finite (hL : (Set.univ : Set L).Finite) :
    IsSupremumDense {x : L | IsJoinIrreducible x} ∧ IsInfimumDense {x : L | IsMeetIrreducible x} := by
    sorry

/-- Definitions 12 and 13 include empty joins and meets. -/
def IsSupSubsemilattice (S : Set L) : Prop := ∀ T : Set L, T ⊆ S → sSup T ∈ S
def IsInfSubsemilattice (S : Set L) : Prop := ∀ T : Set L, T ⊆ S → sInf T ∈ S
def IsCompleteSublattice (S : Set L) : Prop := IsSupSubsemilattice S ∧ IsInfSubsemilattice S

def PreservesSuprema {V : Type v} [CompleteLattice V] (f : L → V) : Prop :=
    ∀ S : Set L, f (sSup S) = sSup (image f S)

def PreservesInfima {V : Type v} [CompleteLattice V] (f : L → V) : Prop :=
    ∀ S : Set L, f (sInf S) = sInf (image f S)

def IsCompleteHomomorphism {V : Type v} [CompleteLattice V] (f : L → V) : Prop :=
    PreservesSuprema f ∧ PreservesInfima f

def meet (x y : L) : L := sInf {x, y}
def join (x y : L) : L := sSup {x, y}

/-- Definition 15. Binary distributivity and modularity. -/
def IsDistributive (L : Type u) [CompleteLattice L] : Prop :=
    ∀ x y z : L, meet x (join y z) = join (meet x y) (meet x z) ∧
        join x (meet y z) = meet (join x y) (join x z)

def IsModular (L : Type u) [CompleteLattice L] : Prop :=
    ∀ x y z : L, x ≤ z → join x (meet y z) = meet (join x y) z

/-- Definition 15, indexed distributivity. Each choice function selects one column per row. -/
def IsCompletelyDistributive (L : Type u) [CompleteLattice L] : Prop :=
    ∀ (S T : Type u) [Nonempty S] [Nonempty T] (a : S → T → L),
        sInf (range (fun s => sSup (range (a s)))) =
            sSup (range (fun f : S → T => sInf (range (fun s => a s (f s)))))

/-- Proposition 3. The order on closed sets is inclusion.
The empty intersection is the full carrier. -/
theorem bounds_of_closures {X : Type u} {C : Collection X} (hc : C.IsClosureSystem)
    (D : Collection X) (hD : D ⊆ C) :
    (⋂₀ D) ∈ C ∧ (∀ A ∈ D, (⋂₀ D) ⊆ A) ∧
    (∀ B ∈ C, (∀ A ∈ D, B ⊆ A) → B ⊆ (⋂₀ D)) ∧
    C.generate (⋃₀ D) ∈ C ∧ (∀ A ∈ D, A ⊆ C.generate (⋃₀ D)) ∧
    ∀ B ∈ C, (∀ A ∈ D, A ⊆ B) → C.generate (⋃₀ D) ⊆ B := by
    sorry

/-- Proposition 3, converse via the principal ideals. -/
theorem principalIdeals_representation :
    Collection.IsClosureSystem (range (fun x : L => {y | y ≤ x})) ∧
    ∀ x y : L, x ≤ y ↔ ({z | z ≤ x} : Set L) ⊆ {z | z ≤ y} := by
    sorry

/-- Definition 26, lattice form (p. 32). -/
def IsSupremumFounded (L : Type u) [CompleteLattice L] : Prop :=
    ∀ x y : L, x < y → ∃ s, IsMinimal {z | z ≤ y ∧ ¬ z ≤ x} s

def IsInfimumFounded (L : Type u) [CompleteLattice L] : Prop :=
    ∀ x y : L, x < y → ∃ t, IsMaximal {z | x ≤ z ∧ ¬ y ≤ z} t

def IsDoublyFounded (L : Type u) [CompleteLattice L] : Prop :=
    IsSupremumFounded L ∧ IsInfimumFounded L

end CompleteLattice

end Aim
