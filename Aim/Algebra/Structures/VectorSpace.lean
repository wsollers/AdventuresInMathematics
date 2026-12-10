import Aim.Algebra.Theorems.Field

/-! # Scalar multiplication and pointwise vector-space certificates -/
namespace Aim

universe u v w

class SMul (F : Type u) (V : Type v) where
  smul : F → V → V

scoped infixr:73 " • " => SMul.smul

instance {I : Type w} {V : Type v} [Add V] : Add (I → V) := ⟨fun f g i => f i + g i⟩
instance {I : Type w} {V : Type v} [Zero V] : Zero (I → V) := ⟨fun _ => 0⟩
instance {I : Type w} {V : Type v} [Neg V] : Neg (I → V) := ⟨fun f i => -f i⟩
instance {I : Type w} {F : Type u} {V : Type v} [SMul F V] : SMul F (I → V) :=
  ⟨fun a f i => a • f i⟩

variable {I : Type w} {F : Type u} {V : Type v}

theorem add_apply [Add V] (f g : I → V) (i : I) : (f + g) i = f i + g i := by rfl
theorem zero_apply [Zero V] (i : I) : (0 : I → V) i = 0 := by rfl
theorem neg_apply [Neg V] (f : I → V) (i : I) : (-f) i = -f i := by rfl
theorem smul_apply [SMul F V] (a : F) (f : I → V) (i : I) : (a • f) i = a • f i := by rfl

/-- Scalar multiplication and its laws over a field. -/
class VectorSpace (F : Type u) (V : Type v) [Field F] [AddCommGroup V] extends SMul F V where
  smul_add : ∀ a v w, smul a (v + w) = smul a v + smul a w
  add_smul : ∀ a b v, smul (a + b) v = smul a v + smul b v
  mul_smul : ∀ a b v, smul (a * b) v = smul a (smul b v)
  one_smul : ∀ v, smul 1 v = v

instance {F : Type u} [Field F] : VectorSpace F F where
  smul := (· * ·)
  smul_add := by sorry
  add_smul := by sorry
  mul_smul := by sorry
  one_smul := by sorry

instance {I : Type w} {V : Type v} [AddCommGroup V] : AddCommGroup (I → V) where
  add f g i := f i + g i
  zero _ := 0
  neg f i := -f i
  add_assoc := by sorry
  zero_add := by sorry
  add_zero := by sorry
  add_neg := by sorry
  neg_add := by sorry
  add_comm := by sorry

instance {F : Type u} {I : Type w} {V : Type v} [Field F] [AddCommGroup V]
    [VectorSpace F V] : VectorSpace F (I → V) where
  smul a f i := a • f i
  smul_add := by sorry
  add_smul := by sorry
  mul_smul := by sorry
  one_smul := by sorry

end Aim
