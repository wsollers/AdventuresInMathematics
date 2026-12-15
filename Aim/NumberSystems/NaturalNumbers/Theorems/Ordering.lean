import Aim.Algebra.Laws.Ordered
import Aim.NumberSystems.NaturalNumbers.Theorems.Addition

/-!
# The order on the natural numbers

Landau, *Foundations of Analysis*, Chapter I, §3, pp. 9–13, read for a
system whose first number is `0`.

The contract gives one statement for `≤` and one for `<`:

* `a ≤ b` exactly when `b = a + d` for some `d`
  (`NaturalNumbers.le_iff_exists_add`);
* `a < b` exactly when `a ≤ b` and not `b ≤ a`
  (`NaturalNumbers.lt_iff_le_not_le`).

Landau's Definition 3 says that `x < y` means `y = x + v` for some `v`.
His numbers start at `1`, so his `v` is never zero. Here `d` may be `0`,
and the same sentence then says `a ≤ b`.

Everything in this file is proved from the first statement, the theorems
of `Theorems/Addition.lean` and induction. Nothing here uses how a system
of natural numbers is constructed, so each theorem holds for every
construction.

| Here | Statement | Landau |
|---|---|---|
| `le_refl` | `a ≤ a` | Definition 5: `x ≤ y` means `x < y` or `x = y` |
| `le_trans` | if `a ≤ b` and `b ≤ c` then `a ≤ c` | Theorem 17 |
| `le_antisymm` | if `a ≤ b` and `b ≤ a` then `a = b` | Theorem 10, the part "at most one" |
| `le_total` | `a ≤ b` or `b ≤ a` | Theorem 10, the part "at least one" |
| `add_le_add_right` | if `a ≤ b` then `a + c ≤ b + c` | Theorem 19 |

The first four are the laws of `Aim/OrderTheory/OrderRelations.lean`, and
the fifth is a law of `Aim/Algebra/Laws/Ordered.lean`. The instance that
says so follows each theorem. With the statement for `<`, which the
contract gives, the first four make the natural numbers a total order:
`Aim/NumberSystems/NaturalNumbers/Satisfies/TotalOrder.lean`.

Two facts are used inside the proofs of `le_antisymm` and `le_total` and
are not stated here: every number is `0` or a successor (Landau's
Theorem 3), and if `a + b = 0` then `b = 0`. Each is one induction.

Not in this file: Theorem 10 as "exactly one of three", the theorems about
`<` (Theorems 11 to 16, 18 and 20 to 26), and Theorem 27 (every non-empty
set of natural numbers has a least element).

Statements are exercises for the learner.

Throughout, `N` is a system of natural numbers and `a`, `b` and `c` are
elements of `N`.
-/

namespace Aim
namespace NaturalNumbers

universe u

-- ## The laws of the order

/-- Every number is less than or equal to itself. -/
theorem le_refl {N : Type u} [NaturalNumbers N] (a : N) :
    a ≤ a := by
  rw [le_iff_exists_add]
  refine ⟨0, ?_⟩
  rw [add_comm]
  rw [zero_add]

/-- `≤` is reflexive, as a law. -/
instance {N : Type u} [NaturalNumbers N] : IsLERefl N :=
  ⟨le_refl⟩

/-- **Theorem 17.** `≤` is transitive. -/
theorem le_trans {N : Type u} [NaturalNumbers N] (a b c : N) :
    a ≤ b → b ≤ c → a ≤ c := by
  intro hab hbc
  rw [le_iff_exists_add]
  rw [le_iff_exists_add] at hab hbc
  obtain ⟨d, hd⟩ := hab     -- d : N,  hd : b = a + d
  obtain ⟨e, he⟩ := hbc     -- e : N,  he : c = b + e
  refine ⟨d+e, ?_⟩
  rw [he, hd]
  rw [add_assoc]

/-- `≤` is transitive, as a law. -/
instance {N : Type u} [NaturalNumbers N] : IsLETrans N :=
  ⟨le_trans⟩

/-- Two numbers that are each less than or equal to the other are equal.
In Landau this is part of Theorem 10: at most one of `x = y`, `x > y` and
`x < y` holds. -/
theorem le_antisymm {N : Type u} [NaturalNumbers N] (a b : N) :
    a ≤ b → b ≤ a → a = b := by
  intro hab hba
  rw [le_iff_exists_add] at hab
  rw [le_iff_exists_add] at hba
  obtain⟨c, hc⟩ := hab
  obtain⟨d, hd⟩ := hba
  have hb := hc
  have ha := hd
  rw [hb] at hd
  rw [add_assoc] at hd
  nth_rw 1 [← IsAddZero.add_zero a] at hd
  have hcd := add_left_cancel a 0 (c + d) hd   -- hcd : 0 = c + d
  have hd_zero : d = 0 := by
    refine zero_induction (fun x => c + x = 0 → x = 0) ?_ ?_ d hcd.symm
    · -- base: c + 0 = 0 gives 0 = 0
      intro _
      rfl
    · -- step: c + succ k = 0 is impossible
      intro k _ hk
      rw [add_succ] at hk
      exact False.elim (zero_not_succ (c + k) hk.symm)
  rw [hd_zero, IsAddZero.add_zero] at ha
  exact ha

/-- `≤` is antisymmetric, as a law. -/
instance {N : Type u} [NaturalNumbers N] : IsLEAntisymm N :=
  ⟨le_antisymm⟩

/-- Any two numbers are comparable. In Landau this is part of Theorem 10:
at least one of `x = y`, `x > y` and `x < y` holds. -/
theorem le_total {N : Type u} [NaturalNumbers N] (a b : N) :
    a ≤ b ∨ b ≤ a := by
  refine zero_induction (fun x => ∀ y : N, x ≤ y ∨ y ≤ x) ?_ ?_ a b
  · -- base: 0 ≤ y
    intro y
    left   -- 0 ≤ y always holds
    rw [le_iff_exists_add]
    exact ⟨y, (zero_add y).symm⟩
  · -- step: from k to succ k
    intro k ih y
    rcases ih y with hk | hy
    · -- case k ≤ y
      rw [le_iff_exists_add] at hk
      obtain ⟨d, hd⟩ := hk
      refine zero_induction (fun z => y = k + z → succ k ≤ y ∨ y ≤ succ k) ?_ ?_ d hd
      · -- base: y = k, so y ≤ succ k
        intro hy
        right
        rw [le_iff_exists_add]
        refine ⟨succ 0, ?_⟩
        rw [IsAddZero.add_zero] at hy
        rw [hy, add_succ, IsAddZero.add_zero]
      · -- step: y = k + succ j, so succ k ≤ y
        intro j _ hy
        left
        rw [le_iff_exists_add]
        refine ⟨j, ?_⟩
        rw [add_succ, ← succ_add] at hy
        exact hy
    · -- case y ≤ k: then y ≤ succ k
      right
      rw [le_iff_exists_add] at hy
      rw [le_iff_exists_add]
      obtain ⟨d, hd⟩ := hy
      refine ⟨succ d, ?_⟩
      rw [add_succ]
      exact congrArg succ hd


/-- `≤` is total, as a law. -/
instance {N : Type u} [NaturalNumbers N] : IsLETotal N :=
  ⟨le_total⟩

-- ## The order and addition

/-- **Theorem 19**, for `≤`. Adding the same number on the right keeps
`≤`. -/
theorem add_le_add_right {N : Type u} [NaturalNumbers N] (a b : N) :
    a ≤ b → ∀ c : N, a + c ≤ b + c := by
  intro hab c
  rw [le_iff_exists_add] at hab
  rw [le_iff_exists_add]
  obtain ⟨d, hd⟩ := hab
  refine ⟨d, ?_⟩
  rw [hd]
  rw [add_assoc, add_comm d c, ← add_assoc]

/-- Adding on the right keeps `≤`, as a law. -/
instance {N : Type u} [NaturalNumbers N] : IsAddLEAddRight N :=
  ⟨add_le_add_right⟩

end NaturalNumbers
end Aim
