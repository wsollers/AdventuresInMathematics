import Aim.SetTheory.Theorems.IndexSets

namespace Aim

-- Missing names are expected with partial imports. With the full set library,
-- catch typos and renames that would otherwise silently disable a rule.
run_cmd do
  let env ← Lean.getEnv
  let laws := deMorganConstructiveRules ++ deMorganClassicalRules
  for name in laws ++ deMorganCollectionBridges.map Prod.fst do
    unless env.contains name do
      throwError "Missing DeMorgan rule {name}"
  for (_, direct) in deMorganCollectionBridges do
    for name in direct do
      unless laws.contains name do
        throwError "No direct DeMorgan rule registered for {name}"

universe u v
variable {X : Type u} [SetModel X] (S T U : Set X)

example : (S ∪ T)ᶜ = Sᶜ ∩ Tᶜ := by
  DeMorgan -classical

example : (S ∩ T)ᶜ = Sᶜ ∪ Tᶜ := by
  fail_if_success DeMorgan -classical
  DeMorgan

example : S \ (T ∪ U) = (S \ T) ∩ (S \ U) := by
  DeMorgan -classical

example : (S \ T) ∪ (S \ U) = S \ (T ∩ U) := by
  DeMorgan

example (x : X) (h : x ∈ (S ∩ (T ∪ U))ᶜ) : x ∈ Sᶜ ∪ (Tᶜ ∩ Uᶜ) := by
  DeMorgan at h
  exact h

variable {I : Type v} (F : Family I X)

example : (⋃ i, F i)ᶜ = (⋂ i, (F i)ᶜ) := by DeMorgan
example : (⋂ i, F i)ᶜ = (⋃ i, (F i)ᶜ) := by DeMorgan
example : S \ (⋂ i, F i) = (⋃ i, S \ F i) := by DeMorgan
example (i : I) : S \ (⋃ j, F j) = (⋂ j, S \ F j) := by
  DeMorgan
  guard_target = Nonempty I
  exact ⟨i⟩

variable [SetModel I] (J : Set I)

example : (⋃ i ∈ J, F i)ᶜ = (⋂ i ∈ J, (F i)ᶜ) := by DeMorgan
example : (⋂ i ∈ J, F i)ᶜ = (⋃ i ∈ J, (F i)ᶜ) := by DeMorgan
example : S \ (⋂ i ∈ J, F i) = (⋃ i ∈ J, S \ F i) := by DeMorgan
example (hJ : J.Nonempty) : S \ (⋃ i ∈ J, F i) = (⋂ i ∈ J, S \ F i) := by
  DeMorgan -classical

example (x : X) : (¬ ∃ i, i ∈ J ∧ x ∈ F i) ↔ ∀ i, i ∈ J → x ∉ F i := by
  DeMorgan

example (x : X) : (¬ ∀ i, i ∈ J → x ∈ F i) ↔ ∃ i, i ∈ J ∧ x ∉ F i := by
  DeMorgan

variable [SetModel (Set X)] (C : Collection X)

-- The collection-to-family conversions are only needed during development
-- of the collection laws. A plain union or intersection should stay intact.
example (x : X) (h : x ∈ ⋃₀ C) (k : x ∈ ⋂₀ C) : x ∈ ⋃₀ C ∧ x ∈ ⋂₀ C := by
  fail_if_success DeMorgan at h
  fail_if_success DeMorgan at k
  exact ⟨h, k⟩

example : (⋃₀ C)ᶜ = (⋂ T ∈ C, Tᶜ) := by DeMorgan
example : (⋂₀ C)ᶜ = (⋃ T ∈ C, Tᶜ) := by DeMorgan
example : S \ ⋂₀ C = (⋃ T ∈ C, S \ T) := by DeMorgan
example (hC : C.Nonempty) : S \ ⋃₀ C = (⋂ T ∈ C, S \ T) := by
  DeMorgan

-- A witness can supply the missing premise after the rewrite.
example (hT : T ∈ C) : S \ ⋃₀ C = (⋂ U ∈ C, S \ U) := by
  DeMorgan
  guard_target = C.Nonempty
  exact ⟨T, hT⟩

example (x : X) (h : x ∈ S \ ⋃₀ C) (hT : T ∈ C) : x ∈ ⋂ U ∈ C, S \ U := by
  DeMorgan at h
  · exact h
  · exact ⟨T, hT⟩

end Aim
