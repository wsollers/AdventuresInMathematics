/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.LawOfComposition
import Aim.Relations.Equivalence.Equivalence

/-!
# Compatible relations and quotient laws

Bourbaki, *Algebra I*, I, §1, no. 6, Definition 11, p. 11: a law and an
equivalence relation `R` on a set are compatible when replacing `x` and `y`
by related elements replaces `x ⊤ y` by a related element. The quotient law,
on the set of classes, sends the class of `x` and the class of `y` to the
class of `x ⊤ y`.

The quotient set is `R.classes Set.univ`, a collection of sets, as in
`Aim/Relations/Equivalence/Equivalence.lean`. The law composes two classes as
subsets and takes everything related to a result. So it chooses no
representative, and compatibility is what makes the answer one class.
-/

namespace Aim

universe u

namespace BinaryOperation

/-- The law is compatible with `R`: from `x` related to `x'` and `y` related
to `y'` it follows that `op x y` is related to `op x' y'`. -/
def CompatibleWith {X : Type u} [SetModel (X × X)] (op : BinaryOperation X)
    (R : Relation X X) : Prop :=
    ∀ x x' y y' : X, (x, x') ∈ R → (y, y') ∈ R → (op x y, op x' y') ∈ R

/-- The quotient law of `op` with respect to `R`, on the set of classes. -/
def quotientLaw {X : Type u} [SetModel X] [SetModel (Set X)] [SetModel (X × X)]
    (op : BinaryOperation X) (R : Relation X X) (R_equivalence : R.IsEquivalenceOn Set.univ)
    (op_compatible : op.CompatibleWith R) :
    LawOfComposition {C : Set X // C ∈ R.classes Set.univ} :=
    fun C D => ⟨R.image (op.onSubsets C.val D.val), by
        obtain ⟨_, reflexive, _, transitive⟩ := R_equivalence
        obtain ⟨a, _, C_eq⟩ := Set.mem_setOf_iff.mp C.property
        obtain ⟨b, _, D_eq⟩ := Set.mem_setOf_iff.mp D.property
        refine Set.mem_setOf_iff.mpr ⟨op a b, Set.mem_univ, ?_⟩
        apply Set.ext
        intro z
        constructor
        ·
            intro z_mem
            obtain ⟨w, w_mem, w_rel_z⟩ := Set.mem_setOf_iff.mp z_mem
            obtain ⟨x, x_mem, y, y_mem, op_eq⟩ := Set.mem_setOf_iff.mp w_mem
            rw [C_eq] at x_mem
            rw [D_eq] at y_mem
            have a_rel_x := Set.mem_setOf_iff.mp x_mem
            have b_rel_y := Set.mem_setOf_iff.mp y_mem
            have composed := op_compatible a x b y a_rel_x b_rel_y
            rw [op_eq] at composed
            exact Set.mem_setOf_iff.mpr (transitive _ _ _ composed w_rel_z)
        ·
            intro z_mem
            have z_mem_class : z ∈ ({y | (op a b, y) ∈ R} : Set X) := z_mem
            have composed_rel_z := Set.mem_setOf_iff.mp z_mem_class
            refine Set.mem_setOf_iff.mpr
                ⟨op a b, Set.mem_setOf_iff.mpr ⟨a, ?_, b, ?_, rfl⟩, composed_rel_z⟩
            ·
                rw [C_eq]
                exact Set.mem_setOf_iff.mpr (reflexive a Set.mem_univ)
            ·
                rw [D_eq]
                exact Set.mem_setOf_iff.mpr (reflexive b Set.mem_univ)⟩

end BinaryOperation

end Aim
