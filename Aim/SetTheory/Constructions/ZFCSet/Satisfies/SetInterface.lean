import Aim.SetTheory.Constructions.ZFCSet.Satisfies.OrderedPairInterface
import Aim.SetTheory.Set

/-! # Certified subsets of a ZFC set

A space identifies an element type with the members of an ambient ZFC set.
One certificate works for the original space, its power space and products.
Comprehension uses the current Separation schema over Lean predicates.

Use `open scoped Aim.ZFCSet` in a section to select these representations.
The scope provides no space for the type of all ZFC objects.
-/

namespace Aim.ZFCSet

noncomputable section

/-- The elements of the ambient set. -/
def Members (A : ZFCSet) : Type := {x : ZFCSet // x ∈ A}

/-- A bijective encoding of X onto the members of a ZFC set. -/
class Space (X : Type) where
  ambient : ZFCSet
  encode : X → ZFCSet
  injective : ∀ {x y}, encode x = encode y → x = y
  mem_iff : ∀ a, a ∈ ambient ↔ ∃ x, encode x = a

instance membersSpace (A : ZFCSet) : Space (Members A) where
  ambient := A
  encode x := x.val
  injective := by
    intro x y h
    exact Subtype.ext h
  mem_iff := by
    intro a
    constructor
    · intro ha
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact x.property

variable {X Y : Type} [D : Space X]

/-- A set in this space is an actual ZFC subset of its ambient set. -/
def Subsets (X : Type) [D : Space X] : Type := {S : ZFCSet // S ⊆ D.ambient}

instance : Membership X (Subsets X) := ⟨fun S x => D.encode x ∈ S.val⟩

private theorem separate (p : X → Prop) :
    ∃ S : Subsets X, ∀ x : X, x ∈ S ↔ p x := by
  obtain ⟨S, hS⟩ := Separation (fun a => ∃ x, p x ∧ D.encode x = a) D.ambient
  refine ⟨⟨S, fun a ha => ((hS a).mp ha).1⟩, ?_⟩
  intro x
  change D.encode x ∈ S ↔ p x
  rw [hS]
  constructor
  · rintro ⟨_, y, hy, h⟩
    exact D.injective h ▸ hy
  · intro hx
    exact ⟨(D.mem_iff _).mpr ⟨x, rfl⟩, x, hx, rfl⟩

instance certificate : SetInterface X (Subsets X) where
  ofPredicate p := Classical.choose (separate p)
  mem_ofPredicate p := Classical.choose_spec (separate p)
  ext := by
    intro S T h
    apply Subtype.ext
    apply Extensionality
    intro a
    constructor
    · intro ha
      obtain ⟨x, rfl⟩ := (D.mem_iff a).mp (S.property a ha)
      exact (h x).mp ha
    · intro ha
      obtain ⟨x, rfl⟩ := (D.mem_iff a).mp (T.property a ha)
      exact (h x).mpr ha

/-- Only types with a ZFC encoding participate in the switch. -/
scoped instance model : SetModel X :=
  ⟨Subsets X, inferInstance, certificate⟩

private def power (A : ZFCSet) := Classical.choose (Powerset A)

private theorem mem_power (A S : ZFCSet) : S ∈ power A ↔ S ⊆ A := by
  exact Classical.choose_spec (Powerset A) S

/-- The subsets of the ambient set are the elements of its power set. -/
instance powerSpace : Space (@Set X (model (X := X))) where
  ambient := power D.ambient
  encode S := S.val
  injective := by
    intro S T h
    exact Subtype.ext h
  mem_iff := by
    intro S
    rw [mem_power]
    constructor
    · intro hS
      exact ⟨⟨S, hS⟩, rfl⟩
    · rintro ⟨T, rfl⟩
      exact T.property

/-- The product is separated from the double power set of the union. -/
private theorem pair_bound {a b A B : ZFCSet} (ha : a ∈ A) (hb : b ∈ B) :
    orderedPair a b ∈ power (power (⋃ (pair A B))) := by
  have haU := (Aim.Union (pair A B) a).mpr ⟨A, (mem_pair A A B).mpr (.inl rfl), ha⟩
  have hbU := (Aim.Union (pair A B) b).mpr ⟨B, (mem_pair B A B).mpr (.inr rfl), hb⟩
  rw [mem_power]
  intro S hS
  rw [mem_power]
  intro x hx
  rw [orderedPair, mem_pair] at hS
  rcases hS with rfl | rfl
  · rw [mem_pair] at hx
    exact hx.elim id id ▸ haU
  · rw [mem_pair] at hx
    rcases hx with rfl | rfl
    · exact haU
    · exact hbU

variable [E : Space Y]

private def encodePair (p : X × Y) : ZFCSet :=
  OrderedPairInterface.pair (D.encode p.1) (E.encode p.2)

private theorem product_exists :
    ∃ P : ZFCSet, ∀ a, a ∈ P ↔ ∃ p : X × Y, encodePair p = a := by
  obtain ⟨P, hP⟩ := Separation (fun a => ∃ p : X × Y, encodePair p = a)
    (power (power (⋃ (pair D.ambient E.ambient))))
  refine ⟨P, ?_⟩
  intro a
  rw [hP]
  constructor
  · exact And.right
  · rintro ⟨p, rfl⟩
    exact ⟨pair_bound ((D.mem_iff _).mpr ⟨p.1, rfl⟩) ((E.mem_iff _).mpr ⟨p.2, rfl⟩), p, rfl⟩

/-- Lean pairs label exactly the Kuratowski pairs of the two spaces. -/
instance productSpace : Space (X × Y) where
  ambient := Classical.choose (product_exists (X := X) (Y := Y))
  encode := encodePair
  injective := by
    intro p q h
    unfold encodePair at h
    obtain ⟨hx, hy⟩ := OrderedPairInterface.pair_eq_pair_iff.mp h
    exact Prod.ext (D.injective hx) (E.injective hy)
  mem_iff := Classical.choose_spec (product_exists (X := X) (Y := Y))

end
end Aim.ZFCSet
