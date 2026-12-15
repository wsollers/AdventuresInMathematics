import Aim.IdentityAndEquality.Interface.Identity

/-!
# Theorems of Identity

The basic laws Tarski derives from Leibniz's law. Proofs are intentionally
left for the learner.

Every theorem states its own binders: the type `X`, the candidate identity
relation `I` on it, and the assumption `[Aim.Identity I]` that `I` satisfies
Leibniz's law.
-/

namespace Aim.Identity

universe u v

/-- Two objects are identical exactly when they have every property in common. -/
theorem iff_forall_iff {X : Type u} {I : X → X → Prop} [hI : Aim.Identity I]
  (x y : X) : I x y ↔ ∀ P : X → Prop, (P x ↔ P y) := by
  constructor
  . -- (⇒) identical elements have the same properties
    intro hIxy
    intro P
    have hleib := hI.leibniz x y
    obtain ⟨hyx, hxy⟩ := hleib.mp hIxy
    constructor
    . -- P x gives P y
      intro hPx
      exact hxy P hPx
    . -- P y gives P x
      intro hPy
      exact hyx P hPy
  . -- (⇐) the same properties give identity, by Leibniz's law
    intro hsame
    have hleib := hI.leibniz x y
    apply hleib.mpr
    constructor
    . -- P y gives P x
      intro P hPy
      exact (hsame P).mpr hPy
    . -- P x gives P y
      intro P hPx
      exact (hsame P).mp hPx

/-- Identical objects may replace one another in any property. -/
theorem replace {X : Type u} {I : X → X → Prop} [hI : Aim.Identity I]
  {x y : X} (hxy : I x y) (P : X → Prop) : P x ↔ P y := by
  have hleib := hI.leibniz x y
  obtain ⟨hback, hfwd⟩ := hleib.mp hxy
  constructor
  . -- P x gives P y
    have himp := (hfwd P)
    exact himp
  . -- P y gives P x
    have himp := (hback P)
    exact himp

/-- Transport a proof of a property from the first object to the second. -/
theorem subst {X : Type u} {I : X → X → Prop} [hI : Aim.Identity I]
  {x y : X} (hxy : I x y) {P : X → Prop} (hx : P x) : P y := by
  exact (replace hxy P).mp hx

/-- Transport a proof of a property from the second object to the first. -/
theorem subst_rev {X : Type u} {I : X → X → Prop} [hI : Aim.Identity I]
  {x y : X} (hxy : I x y) {P : X → Prop} (hy : P y) : P x := by
  exact (replace hxy P).mpr hy

/-- Every object is identical to itself. -/
theorem refl {X : Type u} {I : X → X → Prop} [hI : Aim.Identity I]
  (x : X) : I x x := by
  have hleib := (hI.leibniz x x)
  have ⟨hmp, hmpr⟩ := hleib
  apply hmpr
  constructor
  . -- P x gives P x
    intro P hPx
    exact hPx
  . -- and the same in the other direction
    intro P hPx
    exact hPx

/-- Identity is symmetric. -/
theorem symm {X : Type u} {I : X → X → Prop} [hI : Aim.Identity I]
  {x y : X} (hxy : I x y) : I y x := by
  have hleib := (hI.leibniz x y)
  obtain ⟨hmp, hmpr⟩ := hleib
  have hboth := hmp hxy
  obtain ⟨hback, hfwd⟩ := hboth
  have hiyx := hback (I y)
  have hyy := hI.refl y
  exact hiyx hyy

/-- Identity is transitive. -/
theorem trans {X : Type u} {I : X → X → Prop} [hI : Aim.Identity I]
  {x y z : X} (hxy : I x y) (hyz : I y z) : I x z := by
  have hyx := symm hxy
  --let ha := (fun a => I a z)
  have hreplace := replace hyx (fun a => I a z) -- can use the ha above but info view is not as clean
  have hxz := hreplace.mp hyz
  exact hxz

/-- Objects identical to the same object are identical to each other. -/
theorem euclid {X : Type u} {I : X → X → Prop} [hI : Aim.Identity I]
  {x y z : X} (hxz : I x z) (hyz : I y z) : I x y := by
  have hzx := symm hxz
  have hzy := symm hyz
  have hreplace := replace hzy (fun a => I x a) -- can use the ha above but info view is not as clean
  have hxy := hreplace.mp hxz
  exact hxy

/-- Difference is symmetric. -/
theorem different_symm {X : Type u} {I : X → X → Prop} [hI : Aim.Identity I]
  {x y : X} (hxy : Different I x y) : Different I y x := by
  unfold Different
  unfold Different at hxy
  intro hiyx
  have hixy := symm hiyx
  exact hxy hixy

/-- No object is different from itself. -/
theorem not_different_self {X : Type u} {I : X → X → Prop} [hI : Aim.Identity I]
  (x : X) : ¬ Different I x x := by
  intro h
  exact h (refl (I := I) x)

/-- Difference can be read in either direction. -/
theorem different_comm {X : Type u} {I : X → X → Prop} [hI : Aim.Identity I]
  (x y : X) : Different I x y ↔ Different I y x := by
  constructor
  · exact different_symm
  · exact different_symm

/-- Project identity yields Lean's kernel equality. -/
theorem eq_of_identity {X : Type u} {I : X → X → Prop} [hI : Aim.Identity I]
  {x y : X} (hxy : I x y) : x = y := by
  exact subst hxy (P := fun a => x = a) (Eq.refl x)

/-- Lean's kernel equality yields any identity satisfying Leibniz's law. -/
theorem identity_of_eq {X : Type u} {I : X → X → Prop} [hI : Aim.Identity I]
  {x y : X} (hxy : x = y) : I x y := by
  cases hxy
  exact refl (I := I) x

/-- One-way preservation of every property is sufficient for identity. -/
theorem of_forall_imp {X : Type u} {I : X → X → Prop} [hI : Aim.Identity I]
  {x y : X} (h : ∀ P : X → Prop, P x → P y) : I x y := by
  exact h (fun a => I x a) (refl (I := I) x)

/-- Project difference agrees with Lean's inequality, constructively. -/
theorem different_iff_ne {X : Type u} {I : X → X → Prop} [hI : Aim.Identity I]
  (x y : X) : Different I x y ↔ x ≠ y := by
  constructor
  · intro hd he
    exact hd (identity_of_eq he)
  · intro hn hi
    exact hn (eq_of_identity hi)

/-- Any relation satisfying Leibniz's law agrees with Lean's identity. -/
theorem iff_eq {X : Type u} {I : X → X → Prop} [hI : Aim.Identity I]
  (x y : X) : I x y ↔ x = y := by
  constructor
  . -- (⇒) identity carries the property x = a from x to y
    intro hxy
    have hreplace := replace hxy (fun a => x = a)
    have hxx : x = x := by rfl
    exact hreplace.mp hxx
  . -- (⇐) equal elements are identical
    intro hxy
    --have hreplace := replace hxy (fun a => a = x)
    have hIxy := (hI.identity_of_eq hxy)
    exact hIxy

/-- Functions preserve identity between types carrying identity relations. -/
theorem congrArg {X : Type u} {I : X → X → Prop} [hIx : Aim.Identity I]
  {Y : Type v} {J : Y → Y → Prop} [hIy : Aim.Identity J]
  (f : X → Y) {x y : X} (hxy : I x y) : J (f x) (f y) := by
  have hXleibxy := (hIx.leibniz x y)
  have hYleibxy := (hIy.leibniz (f x) (f y))
  have hr := replace hxy (fun a => J (f x) (f a))
  have hself := refl (I := J) (f x)
  have hji := hr.mp
  exact hji hself

end Aim.Identity
