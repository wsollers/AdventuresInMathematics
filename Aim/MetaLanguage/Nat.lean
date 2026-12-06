import Aim.MetaLanguage.Algorithms.Text

/-!
# Metalanguage natural numbers

`MetaNat` is a natural number written as text: a string of strokes. Zero is
the empty text, three is `|||`. The arithmetic is done on the text:

| Operation | On the text | Uses |
|---|---|---|
| `0` | the empty text | |
| `succ n` | write one more stroke at the end of `n` | append |
| `m + n` | write `n` after `m` | append |
| `m * n` | put a copy of `m` in place of each stroke of `n` | `MetaList.substitute` |
| `m.sub? n` | cut `n` off the front of `m`; `none` when `m` is too short | `MetaList.cutPrefix?` |
| `m ≤ n` | `m` begins `n` | Lean's `<+:` |

`MetaNat` is an `abbrev` for `MetaList Stroke`, as `MetaSet`, `MetaTuple`
and `MetaList` are abbreviations: a number is a text, so `m ++ n`,
`m.length` and every lemma about lists apply to it as stated.

The literal `3` is the text `|||`, for every literal. `toNat` counts the
strokes and `ofNat` writes them, and the last section says that the
arithmetic here agrees with the arithmetic of Lean's `Nat` under them.

This is a tool of the metalanguage, not a construction of the natural
numbers. It has no certificate against the `NaturalNumbers` contract: the
metalanguage imports no number system, and no object-level layer imports
the metalanguage. Arities, variable indices and lengths (`MetaTuple X k`,
`List.length`) are still Lean's `Nat`.

Source of the idea: arithmetic built on joining strings, as in Quine,
"Concatenation as a basis for arithmetic", *Journal of Symbolic Logic* 11
(1946). The paper is not in the library and was not read for this file;
the definitions here are the plain ones above, not a transcription of his.
In the library: Mendelson, *Number Systems and the Foundations of
Analysis*, §2.8, p. 82, item (1), describes the natural numbers as
expressions made of vertical strokes, each got from the last by appending a
stroke. His start at one stroke; here zero is the empty text. He gives the
view as one attempt to say what the numbers are and objects to it; here it
is only a way of writing them.

Every theorem here is a learner exercise. Each was proved in a scratch file
on 6 December 2026, so each is provable as stated.
-/

namespace Aim

/-- The one symbol a numeral is written with. -/
inductive Stroke : Type where
  | stroke : Stroke
  deriving DecidableEq

/-- A natural number of the metalanguage: a text of strokes. -/
abbrev MetaNat : Type :=
  MetaList Stroke

namespace MetaNat

-- ## The operations

/-- Write one more stroke at the end. -/
def succ (n : MetaNat) : MetaNat :=
  n ++ [Stroke.stroke]

/-- Write `n` after `m`. -/
def add (m n : MetaNat) : MetaNat :=
  m ++ n

/-- Put a copy of `m` in place of each stroke of `n`. -/
def mul (m n : MetaNat) : MetaNat :=
  MetaList.substitute n Stroke.stroke m

/-- Cut `n` off the front of `m`. The answer is `none` when `m` has fewer
strokes than `n`. -/
def sub? (m n : MetaNat) : Option MetaNat :=
  MetaList.cutPrefix? m n

/-- Count the strokes. -/
def toNat (n : MetaNat) : Nat :=
  n.length

/-- Write `k` strokes. -/
def ofNat (k : Nat) : MetaNat :=
  List.replicate k Stroke.stroke

/-- The literal `k` is the text of `k` strokes. -/
instance (k : Nat) : OfNat MetaNat k :=
  ⟨ofNat k⟩

instance : Add MetaNat :=
  ⟨add⟩

instance : Mul MetaNat :=
  ⟨mul⟩

/-- `m ≤ n` means that the text `m` begins the text `n`. -/
instance : LE MetaNat :=
  ⟨fun m n => m <+: n⟩

instance (m n : MetaNat) : Decidable (m ≤ n) :=
  inferInstanceAs (Decidable (m <+: n))

-- ## Zero and the successor

/-- A stroke written in front is a stroke written at the end. -/
theorem stroke_cons
    (n : MetaNat) :
    Stroke.stroke :: n = succ n := by
  sorry

/-- A successor is not zero. -/
theorem succ_ne_zero
    (n : MetaNat) :
    succ n ≠ 0 := by
  sorry

/-- Two numbers with the same successor are the same number. -/
theorem succ_injective
    {m n : MetaNat} (h : succ m = succ n) :
    m = n := by
  sorry

/-- Induction: a property of zero that passes from each number to its
successor holds of every number. -/
theorem induction
    (p : MetaNat → Prop) (zero : p 0) (step : ∀ n, p n → p (succ n)) :
    ∀ n, p n := by
  sorry

-- ## Addition

/-- Adding zero changes nothing. -/
theorem add_zero
    (m : MetaNat) :
    m + 0 = m := by
  sorry

/-- Adding a successor. -/
theorem add_succ
    (m n : MetaNat) :
    m + succ n = succ (m + n) := by
  sorry

/-- Addition is commutative. Joining texts is not, in general: this holds
because a numeral has only one symbol. -/
theorem add_comm
    (m n : MetaNat) :
    m + n = n + m := by
  sorry

-- ## Multiplication

/-- Multiplying by zero gives zero. -/
theorem mul_zero
    (m : MetaNat) :
    m * 0 = 0 := by
  sorry

/-- Multiplying by a successor. -/
theorem mul_succ
    (m n : MetaNat) :
    m * succ n = m * n + m := by
  sorry

-- ## Order and subtraction

/-- `m ≤ n` exactly when something added to `m` gives `n`. -/
theorem le_iff_exists_add
    (m n : MetaNat) :
    m ≤ n ↔ ∃ d : MetaNat, n = m + d := by
  sorry

/-- Cutting `n` off `m` leaves `d` exactly when `m` is `n + d`. -/
theorem sub?_eq_some_iff
    (m n d : MetaNat) :
    m.sub? n = some d ↔ m = n + d := by
  sorry

-- ## Agreement with Lean's `Nat`

/-- Writing `k` strokes and counting them gives `k`. -/
theorem toNat_ofNat
    (k : Nat) :
    toNat (ofNat k) = k := by
  sorry

/-- Counting the strokes of `n` and writing that many gives `n`. -/
theorem ofNat_toNat
    (n : MetaNat) :
    ofNat (toNat n) = n := by
  sorry

/-- Counting respects the successor. -/
theorem toNat_succ
    (n : MetaNat) :
    toNat (succ n) = toNat n + 1 := by
  sorry

/-- Counting respects addition. -/
theorem toNat_add
    (m n : MetaNat) :
    toNat (m + n) = toNat m + toNat n := by
  sorry

/-- Counting respects multiplication. -/
theorem toNat_mul
    (m n : MetaNat) :
    toNat (m * n) = toNat m * toNat n := by
  sorry

/-- Counting respects the order. -/
theorem le_iff_toNat_le
    (m n : MetaNat) :
    m ≤ n ↔ toNat m ≤ toNat n := by
  sorry

end MetaNat
end Aim
