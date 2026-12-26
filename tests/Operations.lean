import Aim.Algebra.Structures.Monoid
import Aim.Algebra.Structures.Semiring
import Aim.Algebra.Theorems.BinaryOperation
import Aim.Algebra.Operations.OperationsAggregator
import Aim.Algebra.Elements.ElementsAggregator
import Aim.Algebra.Structures.PointedMagmaData
import Aim.Algebra.Structures.BareSet

/-! Checks for the general laws of a binary operation in
`Aim/Algebra/Laws/Operation.lean`: that a bundle gives the general laws of
its addition and multiplication, that any operation can be chosen as the
addition, that the operation certificate applies, and a non-example for the
identity. These check definitions, not learner theorem exercises. -/

open scoped Aim

universe u

-- ## A bundle gives the general laws

/-- In an additive monoid, `0` is the identity of addition. -/
example {X : Type u} [Aim.AddMonoid X] :
    (Aim.addition X).IsIdentity 0 := by
    exact Aim.isIdentity_zero_iff.mpr ⟨inferInstance, inferInstance⟩

/-- In an additive monoid, addition is associative. -/
example {X : Type u} [Aim.AddMonoid X] : (Aim.addition X).Associative := by
    exact Aim.isAddAssoc_iff.mp inferInstance

/-- In a commutative semiring, multiplication distributes over addition. -/
example {X : Type u} [Aim.CommSemiring X] :
    (Aim.multiplication X).DistributiveOver (Aim.addition X) := by
    exact ⟨Aim.isMulAdd_iff.mp inferInstance, Aim.isAddMul_iff.mp inferInstance⟩

/-- In a commutative semiring, `0` is the absorbing element of
multiplication. -/
example {X : Type u} [Aim.CommSemiring X] :
    (Aim.multiplication X).IsAbsorbing 0 := by
    exact Aim.isAbsorbing_zero_iff.mpr ⟨inferInstance, inferInstance⟩

-- ## The general law is the law at the notation

/-- A general law closes a goal written with `+` by `exact`. -/
example {X : Type u} [Zero X] [Add X] (a : X)
    (h : (Aim.addition X).IsRightIdentity 0) : a + 0 = a := by
    exact h a

/-- To rewrite with a general law, restate it in the goal's words first. -/
example {X : Type u} [Zero X] [Add X] (a b : X)
    (h : (Aim.addition X).IsRightIdentity 0) (hab : a = b) : a + 0 = b := by
    have h0 : a + 0 = a := h a
    rw [h0]
    exact hab

-- ## Any operation can be chosen as the addition

/-- An addition on `X` is a binary operation on `X` that is written `+`. -/
example {X : Type u} (op : Aim.BinaryOperation X) : Add X := by
    exact ⟨op⟩

-- ## The operation certificate

/-- The addition of any type is total. -/
example {X : Type u} [Add X] : (Aim.addition X).toRelation.Total := by
    exact (Aim.addition X).toRelation_total

/-- The addition of any type is single-valued. -/
example {X : Type u} [Add X] : (Aim.addition X).toRelation.SingleValued := by
    exact (Aim.addition X).toRelation_singleValued

-- ## Non-example for the identity

/-- "Take the second." Every element is a left identity of this operation
and it has no identity, so the left law alone does not pick out one
element. -/
def second : Aim.BinaryOperation Bool := fun _ b => b

/-- Every element is a left identity of `second`. -/
example (e : Bool) : second.IsLeftIdentity e := by
    intro a
    rfl

/-- `second` has no identity. -/
example : ¬ second.HasIdentity := by
    intro h
    obtain ⟨e, he⟩ := h
    have ht : second true e = true := he.2 true
    have hf : second false e = false := he.2 false
    have h1 : e = true := ht
    have h2 : e = false := hf
    rw [h1] at h2
    exact Bool.noConfusion h2

-- ## Laws of composition

section LawsOfComposition
open Aim

private abbrev minus : LawOfComposition Nat := fun a b => a - b

-- The law, its mapping on pairs and its opposite all compute.
#guard minus 5 3 == 2
#guard minus.toMapping (5, 3) == 2
#guard minus.opposite 3 5 == 2
#guard LawOfComposition.ofMapping minus.toMapping 5 3 == 2

-- Left translation by 5 is 5 - x. Right translation by 5 is x - 5.
#guard minus.leftTranslation 5 3 == 2
#guard minus.rightTranslation 5 7 == 2

-- Each derived action has two laws of action.
#guard minus.leftAction.lawOfLeftAction (5, 3) == 2
#guard minus.leftAction.lawOfRightAction (3, 5) == 2

/-- 0 is not left cancellable under truncated subtraction: 0 - 1 = 0 - 2. -/
example : ¬ minus.IsLeftCancellable 0 := by
    intro zero_cancellable
    exact absurd (zero_cancellable 1 2 rfl) (by decide)

-- ## A specified set

private def Positives : Set Nat := {n : Nat | 0 < n}

private theorem positives_stable : (addition Nat).IsStable Positives := by
    intro a b a_mem _
    exact Set.mem_setOf_iff.mpr (Nat.add_pos_left (Set.mem_setOf_iff.mp a_mem) b)

private def positiveAddition : LawOfComposition {n : Nat // n ∈ Positives} :=
    (addition Nat).inducedLaw Positives positives_stable

private def two : {n : Nat // n ∈ Positives} := ⟨2, Set.mem_setOf_iff.mpr (by decide)⟩

#guard (positiveAddition two two).val == 4
#guard (positiveAddition.opposite two two).val == 4

/-- The laws apply to a law on a specified set with no second definition. -/
example : Prop := positiveAddition.Associative

/-- The elements of a bare set are a carrier for a law, with its mapping. -/
example (S : BareSet Nat) (op : LawOfComposition S.Elements) : Mapping (S ×ˢ S) S := by
    exact op.toMappingOn

/-- The odd numbers are not stable under addition: 1 + 1 = 2. -/
example : ¬ (addition Nat).IsStable ({n : Nat | n % 2 = 1} : Set Nat) := by
    intro odd_stable
    have one_odd : 1 ∈ ({n : Nat | n % 2 = 1} : Set Nat) := Set.mem_setOf_iff.mpr rfl
    exact absurd (Set.mem_setOf_iff.mp (odd_stable 1 1 one_odd one_odd)) (by decide)

-- ## A quotient

private def sameParity : Relation Nat Nat := {p : Nat × Nat | p.1 % 2 = p.2 % 2}

private theorem mem_sameParity {a b : Nat} : (a, b) ∈ sameParity ↔ a % 2 = b % 2 := by
    exact Set.mem_setOf_iff

private theorem sameParity_equivalence : sameParity.IsEquivalenceOn Set.univ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    ·
        intro p _
        exact Set.mem_prod_iff.mpr ⟨Set.mem_univ, Set.mem_univ⟩
    ·
        intro a _
        exact mem_sameParity.mpr rfl
    ·
        intro a b a_rel_b
        exact mem_sameParity.mpr (mem_sameParity.mp a_rel_b).symm
    ·
        intro a b c a_rel_b b_rel_c
        exact mem_sameParity.mpr ((mem_sameParity.mp a_rel_b).trans (mem_sameParity.mp b_rel_c))

private theorem addition_compatible : (addition Nat).CompatibleWith sameParity := by
    intro a a' b b' a_rel b_rel
    have a_eq := mem_sameParity.mp a_rel
    have b_eq := mem_sameParity.mp b_rel
    refine mem_sameParity.mpr ?_
    show (a + b) % 2 = (a' + b') % 2
    rw [Nat.add_mod, a_eq, b_eq, ← Nat.add_mod]

/-- Addition passes to the two classes, even and odd. -/
example : LawOfComposition {C : Set Nat // C ∈ sameParity.classes Set.univ} := by
    exact (addition Nat).quotientLaw sameParity sameParity_equivalence addition_compatible

-- ## The tuple stores the law

example (N : Type u) [Zero N] [Add N] : PointedMagmaData := by
    exact ⟨N, 0, (· + ·)⟩

end LawsOfComposition
