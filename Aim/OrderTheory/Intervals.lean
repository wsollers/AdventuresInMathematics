import Aim.OrderTheory.SetOrder
import Aim.OrderTheory.Inclusion
import Aim.OrderTheory.Between
import Aim.SetTheory.Theorems.Membership
/-!
# Intervals as Sets

Intervals are project-owned sets of elements of an ordered carrier, not new
order instances on the carrier. Definitions use only the comparisons they need;
derived results state their order laws explicitly. No field, completeness,
lattice, or decidability assumption is required here.

Use SetBelow, SetStrictlyBelow, EgliMilner, Set.Disjoint, and Set.Overlaps on
these sets. No single global order on intervals is chosen. Closed interval
endpoint characterizations require nonempty intervals. The letters in Icc,
Ico, Ioc, Ioo, Ici, Ioi, Iic, and Iio mean closed, open, and infinite.
-/

namespace Aim.Set

universe u

variable {X : Type u} [SetModel X]

/-- The closed interval from `a` to `b`. -/
def Icc [LE X] (a b : X) : Set X :=
  {x | a ≤ x ∧ x ≤ b}

/-- Readable name for `Icc`. -/
abbrev closedInterval [LE X] (a b : X) : Set X :=
  Icc a b

/-- Membership in `Icc` is exactly its endpoint comparison condition. -/
theorem mem_Icc_iff [LE X] {a b x : X} :
    x ∈ Icc a b ↔ a ≤ x ∧ x ≤ b := by
  unfold Icc
  exact Set.mem_setOf_iff

/-- The interval including `a` and excluding `b`. -/
def Ico [LE X] [LT X] (a b : X) : Set X :=
  {x | a ≤ x ∧ x < b}

/-- Readable name for `Ico`. -/
abbrev closedOpenInterval [LE X] [LT X] (a b : X) : Set X :=
  Ico a b

/-- Membership in `Ico` is exactly its endpoint comparison condition. -/
theorem mem_Ico_iff [LE X] [LT X] {a b x : X} :
    x ∈ Ico a b ↔ a ≤ x ∧ x < b := by
  unfold Ico
  exact Set.mem_setOf_iff

/-- The interval excluding `a` and including `b`. -/
def Ioc [LE X] [LT X] (a b : X) : Set X :=
  {x | a < x ∧ x ≤ b}

/-- Readable name for `Ioc`. -/
abbrev openClosedInterval [LE X] [LT X] (a b : X) : Set X :=
  Ioc a b

/-- Membership in `Ioc` is exactly its endpoint comparison condition. -/
theorem mem_Ioc_iff [LE X] [LT X] {a b x : X} :
    x ∈ Ioc a b ↔ a < x ∧ x ≤ b := by
  unfold Ioc
  exact Set.mem_setOf_iff

/-- The open interval from `a` to `b`. -/
def Ioo [LT X] (a b : X) : Set X :=
  {x | a < x ∧ x < b}

/-- Readable name for `Ioo`. -/
abbrev openInterval [LT X] (a b : X) : Set X :=
  Ioo a b

/-- Membership in `Ioo` is exactly its endpoint comparison condition. -/
theorem mem_Ioo_iff [LT X] {a b x : X} :
    x ∈ Ioo a b ↔ a < x ∧ x < b := by
  unfold Ioo
  exact Set.mem_setOf_iff

/-- The upper ray including `a`. -/
def Ici [LE X] (a : X) : Set X :=
  {x | a ≤ x}

/-- Readable name for `Ici`. -/
abbrev closedUpperRay [LE X] (a : X) : Set X :=
  Ici a

/-- Membership in `Ici` is exactly its endpoint comparison condition. -/
theorem mem_Ici_iff [LE X] {a x : X} :
    x ∈ Ici a ↔ a ≤ x := by
  unfold Ici
  exact Set.mem_setOf_iff

/-- The upper ray excluding `a`. -/
def Ioi [LT X] (a : X) : Set X :=
  {x | a < x}

/-- Readable name for `Ioi`. -/
abbrev openUpperRay [LT X] (a : X) : Set X :=
  Ioi a

/-- Membership in `Ioi` is exactly its endpoint comparison condition. -/
theorem mem_Ioi_iff [LT X] {a x : X} :
    x ∈ Ioi a ↔ a < x := by
  unfold Ioi
  exact Set.mem_setOf_iff

/-- The lower ray including `b`. -/
def Iic [LE X] (b : X) : Set X :=
  {x | x ≤ b}

/-- Readable name for `Iic`. -/
abbrev closedLowerRay [LE X] (b : X) : Set X :=
  Iic b

/-- Membership in `Iic` is exactly its endpoint comparison condition. -/
theorem mem_Iic_iff [LE X] {b x : X} :
    x ∈ Iic b ↔ x ≤ b := by
  unfold Iic
  exact Set.mem_setOf_iff

/-- The lower ray excluding `b`. -/
def Iio [LT X] (b : X) : Set X :=
  {x | x < b}

/-- Readable name for `Iio`. -/
abbrev openLowerRay [LT X] (b : X) : Set X :=
  Iio b

/-- Membership in `Iio` is exactly its endpoint comparison condition. -/
theorem mem_Iio_iff [LT X] {b x : X} :
    x ∈ Iio b ↔ x < b := by
  unfold Iio
  exact Set.mem_setOf_iff

/-- A closed interval is nonempty exactly when its endpoints are ordered. -/
theorem nonempty_Icc_iff [Preorder X] (a b : X) :
    Nonempty (Icc a b) ↔ a ≤ b := by
    constructor
    . --
      intro hmem
      rw [Nonempty] at hmem
      obtain ⟨mem, hmem⟩ := hmem
      have g := mem_Icc_iff.mp hmem
      exact le_trans g.1 g.2
    . --
      intro hran
      rw [Nonempty]
      refine ⟨a, ?_⟩
      rw [mem_Icc_iff]
      constructor
      . --
        exact le_refl a
      . --
        exact hran

/-- In a densely ordered type, an open interval is nonempty exactly when its
endpoints are strictly ordered.

  ∀ a b : X,  Nonempty (Ioo a b) ↔ a < b

Left to right uses transitivity of `<` only. Right to left is density: the
element it gives strictly between `a` and `b` is the member. Without density
the statement is false: in the integers `Ioo 0 1` is empty and `0 < 1`.

Mathlib's name for this is `Set.nonempty_Ioo`, without `_iff`. -/
theorem nonempty_Ioo_iff [Preorder X] [DenselyOrdered X] (a b : X) :
    Nonempty (Ioo a b) ↔ a < b := by
  sorry

/-- The left endpoint of a closed interval belongs to it when the endpoints
are ordered.

  ∀ a b : X,  a ≤ b → a ∈ Icc a b

Mathlib's `Set.left_mem_Icc` is the two-way statement `a ∈ Icc a b ↔ a ≤ b`. -/
lemma left_mem_Icc [LE X] [IsLERefl X] {a b : X}
    (hab : a ≤ b) : a ∈ Icc a b := by
  rw [mem_Icc_iff]
  have haa := le_refl a
  exact ⟨haa, hab⟩

/-- The right endpoint of a closed interval belongs to it when the endpoints
are ordered.

  ∀ a b : X,  a ≤ b → b ∈ Icc a b

Mathlib's `Set.right_mem_Icc` is the two-way statement `b ∈ Icc a b ↔ a ≤ b`. -/
lemma right_mem_Icc [LE X] [IsLERefl X] {a b : X}
    (hab : a ≤ b) : b ∈ Icc a b := by
  rw [mem_Icc_iff]
  have hbb := le_refl b
  exact ⟨hab, hbb⟩

/-- Containment of a nonempty closed interval is determined by its endpoints. -/
theorem Icc_subset_Icc_iff [Preorder X] {a b c d : X}
    (hab : a ≤ b) : Icc a b ⊆ Icc c d ↔ c ≤ a ∧ b ≤ d := by

  constructor
  . --
    intro hint
    constructor
    . --
      rw [Set.subset_def] at hint
      have ha := hint a (left_mem_Icc hab)
      rw [mem_Icc_iff] at ha
      exact ha.1
    . --
      rw [Set.subset_def] at hint
      have hb := hint b (right_mem_Icc hab)
      rw [mem_Icc_iff] at hb
      exact hb.2
  . --
    intro hand
    rw [Set.subset_def]
    intro x
    intro hxInLeft
    rw [mem_Icc_iff] at hxInLeft
    rw [mem_Icc_iff]
    constructor
    . --
      exact le_trans hand.1 hxInLeft.1
    . --
      exact le_trans hxInLeft.2 hand.2

/-- Nonempty closed intervals are separated exactly when the inner endpoints are ordered. -/
theorem setBelow_Icc_iff [Preorder X] {a b c d : X}
    (hab : a ≤ b) (hcd : c ≤ d) :
    SetBelow (Icc a b) (Icc c d) ↔ b ≤ c := by
  constructor
  . --
    intro hBelow
    exact hBelow b (right_mem_Icc hab) c (left_mem_Icc hcd)
  . --
    intro hbc
    intro x hx y hy
    rw [mem_Icc_iff] at hx hy
    have hxb_bc : x ≤ c := le_trans hx.2 hbc
    exact le_trans hxb_bc hy.1


/-- Strict separation of nonempty closed intervals compares the inner endpoints strictly. -/
theorem setStrictlyBelow_Icc_iff [Preorder X] {a b c d : X}
    (hab : a ≤ b) (hcd : c ≤ d) :
    SetStrictlyBelow (Icc a b) (Icc c d) ↔ b < c := by
  constructor
  . --
    intro hBelow
    exact hBelow b (right_mem_Icc hab) c (left_mem_Icc hcd)
  . --
    intro hbc
    intro x hx y hy
    rw [mem_Icc_iff] at hx hy
    have hxc : x < c := lt_of_le_of_lt hx.2 hbc
    exact lt_of_lt_of_le hxc hy.1


/-- Egli–Milner comparison of nonempty closed intervals compares corresponding endpoints. -/
theorem egliMilner_Icc_iff [Preorder X] {a b c d : X}
    (hab : a ≤ b) (hcd : c ≤ d) :
    EgliMilner (Icc a b) (Icc c d) ↔ a ≤ c ∧ b ≤ d := by
  sorry

end Aim.Set
