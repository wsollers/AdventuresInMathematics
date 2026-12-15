# Linear Ordinary Differential Equations: Scope and Design

This is the design for backlog item ODE-001. It was discussed on
7 December 2026 and recorded the same day at the user's request. The work is
deferred: the user said "we wont be doing this for awhile, a lot to work to".
This file does not authorize any Lean file, and none was added.

The sketch at the end compiled as one scratch file against the project
(Lean 4.32.1, `lake env lean`), with 12 statements left as `sorry` and
nothing proved. The scratch file declared its own stand-ins for the
derivative, continuity, finite sums, powers, the exponential and the
trigonometric functions, because the project has none of them yet.

**Source not read.** Coddington, *An Introduction to Ordinary Differential
Equations*, is not in the Librarian index. The section list below is from
memory of the book's table of contents and has to be checked against the
book before anything is written.

## Decided by the user

- Ordinary differential equations only. Partial differential equations are
  "way later".
- Linear equations, "just enough for Coddington Chapter 2 and 3".
- "Mostly computational."
- Declare a linear differential equation, and a way to say that a function
  is a solution of it, so that a worked example can be written as a Lean
  `example`.
- Deferred. Other work comes first.

Everything below is Claude's recommendation from the discussion. The user
has not confirmed any of it.

## The design

One structure for the equation, one predicate for "is a solution", one
structure for the initial conditions.

```lean
/-- y⁽ⁿ⁾ + aₙ₋₁(x) y⁽ⁿ⁻¹⁾ + ⋯ + a₁(x) y' + a₀(x) y = b(x) -/
structure LinearODE (F : Type u) (n : Nat) where
  coeff : Fin n → F → F
  rhs : F → F

/-- The left side L(φ). -/
noncomputable def LinearODE.lhs {F : Type u} [OrderedField F] {n : Nat}
    (E : LinearODE F n) (φ : F → F) : F → F :=
  fun x => iterDeriv n φ x + finSum fun k : Fin n => E.coeff k x * iterDeriv k φ x

/-- φ is a solution of the equation on I. -/
structure LinearODE.HasSolutionOn {F : Type u} [OrderedField F] {n : Nat}
    (E : LinearODE F n) (φ : F → F) (I : Set F) : Prop where
  differentiable : TimesDifferentiableOn n φ I
  eq : ∀ x : F, x ∈ I → E.lhs φ x = E.rhs x

/-- The values of φ, φ', …, φ⁽ⁿ⁻¹⁾ at `point`. -/
structure InitialCondition (F : Type u) (n : Nat) where
  point : F
  value : Fin n → F
```

Around these:

| Name | Meaning |
| --- | --- |
| `E.IsHomogeneous` | the right side is zero |
| `E.homogeneous` | the equation `L(y) = 0` that belongs to `L(y) = b` |
| `LinearODE.const a b` | the equation with constant coefficients `a` and right side `b` |
| `charPoly a r` | the characteristic polynomial `rⁿ + aₙ₋₁ rⁿ⁻¹ + ⋯ + a₀`, as a function of `r` |
| `c.IsSatisfiedBy φ` | `φ` satisfies the initial conditions `c` |
| `E.HasSolutionOfIVPOn c φ I` | `φ` is a solution on `I` of the initial value problem |
| `LinearIndependentOn φ I` | the functions `φ 0, …, φ (m-1)` are linearly independent on `I` |
| `wronskian₂ φ₁ φ₂` | the Wronskian of two functions |

A worked example reads:

```lean
-- sin is a solution of y'' + y = 0 on the whole line
example {F : Type u} [OrderedField F] [HasTrig F] :
    (LinearODE.const (fun | 0 => (1 : F) | 1 => 0) fun _ => 0 : LinearODE F 2).HasSolutionOn
      sin Set.univ := by
  sorry
```

The first-order linear equation `y' + a(x) y = b(x)` of Coddington's
chapter 1 is the case `n = 1` of the same structure.

## Scope, by section

| Coddington | In the first pass | Left out, and why |
| --- | --- | --- |
| 2.1–2.6: order 2, constant coefficients | solutions from the roots, initial value problems, independence, the Wronskian, the equation with a right side | complex roots only in their real form `e^{αx} cos βx`, `e^{αx} sin βx` |
| 2.7–2.10: order `n` | the equation, `L(e^{rx}) = p(r) e^{rx}`, a root gives a solution | repeated roots of order `n` need polynomials; the `n × n` Wronskian needs determinants |
| 2.11–2.12: annihilator method, algebra of operators | nothing | needs polynomials in the operator |
| 3.1–3.4: variable coefficients | existence and uniqueness stated, superposition, independence and the Wronskian for order 2 | the existence proof, which Coddington also defers |
| 3.5–3.6: reduction of order, the equation with a right side | variation of constants, stated with `u₁` and `u₂` given by their derivatives | the formula with integrals, until there is an integral |
| 3.7–3.9: analytic coefficients, the Legendre equation | nothing | needs power series |

## What the equations need first

The project has none of these on 7 December 2026.
`Aim/Analysis/Derivative.lean` and `Aim/Analysis/Limits.lean` have no
declarations.

- **A derivative.** The sketch uses `HasDerivAt f c x` as the definition and
  a function `deriv f` that is the derivative where there is one and `0`
  elsewhere, as Mathlib does. That function is what lets `L(φ)` be written
  as the book writes it.
- **Derivative rules for the examples:** sums, constant multiples, products,
  and `e^{rx}`.
- **`exp`, `sin` and `cos`.** The sketch declares them as interfaces by
  their defining properties (`exp' = exp` and `exp 0 = 1`; `sin' = cos`,
  `cos' = -sin`, `sin 0 = 0`, `cos 0 = 1`). No construction is needed to
  compute with them.
- **A finite sum and natural-number powers.** The finite sum is the one in
  the sketch of
  [spaces-and-euclidean-notes.md](spaces-and-euclidean-notes.md).
- **Continuity on a set, and "`I` is an interval".** Used only in the
  hypotheses of the chapter 3 theorems.

## Costs known

- **Real values only.** Coddington's functions are complex-valued. The
  sketch has `φ : F → F`. Complex values later mean a second type argument
  for the values, which changes every signature. Having it from the start
  would need the derivative of a function into a normed space, which does
  not exist. The recommendation is to stay real and accept this as the one
  known later change.
- **Endpoints.** `HasDerivAt` is two-sided, so a solution on a closed
  interval fails at the endpoints. Chapters 2 and 3 mostly use the whole
  line or an open interval. A one-sided derivative is the later fix.
- **The index.** `coeff k` multiplies the `k`-th derivative, which matches
  the characteristic polynomial. Coddington's `a_j` is `coeff (n - j)`.
- **The sum ends in `+ 0`.** For order 2, `E.lhs φ x` unfolds by `rfl` to
  `φ'' x + (a₀ x * φ x + (a₁ x * φ' x + 0))`. One lemma, `lhs_two`, gives
  the book's form.
- **A pair of functions as a list.** `LinearIndependentOn` takes
  `Fin m → F → F`; two functions are written
  `(m := 2) (fun | 0 => φ₁ | 1 => φ₂)`. The index type has to be given.

## Open choices

1. **The name of the predicate.** The sketch uses `HasSolutionOn`, after
   `HasDerivAt`: "the equation has the solution `φ` on `I`". The other
   candidate is `IsSolutionOn`. The user's own suggestions were "SolutionTo"
   and "for".
2. **`deriv` as a function with `0` where there is no derivative.** This
   belongs to the analysis files; the design here depends on it.
3. **`exp`, `sin` and `cos` as interfaces** before any construction.
4. **Whether the interval is an argument of the predicate**, as in the
   sketch, or a field of the equation.

## Not tested

- No statement is proved. No worked example was carried through, so the
  claim that the examples are short computations is untested.
- Equations of order `n` with repeated roots, the `n × n` Wronskian, the
  annihilator method and power series were not stated.
- Complex-valued solutions and systems of equations were not tried.
- The exponential and trigonometric interfaces were not checked against a
  construction.

## The file that was compiled

<details>
<summary>The scratch file (12 statements with <code>sorry</code>)</summary>

```lean
import Aim.Algebra.Structures.Field
import Aim.Algebra.Theorems.Field
import Aim.Algebra.Theorems.OrderedField.AbsoluteValue.AbsoluteValue
import Aim.OrderTheory.Intervals
import Aim.Algebra.Numerals
import Aim.SetTheory.Set
import Aim.SetTheory.Predicates

namespace Aim
universe u

/-! # Part 1. What the equations need from analysis (stand-ins, not the design) -/

/-- A finite sum. -/
def finSum {F : Type u} [Zero F] [Add F] {n : Nat} (f : Fin n → F) : F :=
  Fin.foldr n (fun i acc => f i + acc) 0

/-- `x` multiplied by itself `k` times. -/
def natPow {F : Type u} [Field F] (x : F) : Nat → F
  | 0 => 1
  | k + 1 => natPow x k * x

/-- `f` has derivative `c` at `x`. -/
def HasDerivAt {F : Type u} [OrderedField F] (f : F → F) (c x : F) : Prop :=
  ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ h : F, h ≠ 0 → abs h < δ → abs ((f (x + h) - f x) / h - c) < ε

def DifferentiableAt {F : Type u} [OrderedField F] (f : F → F) (x : F) : Prop :=
  ∃ c : F, HasDerivAt f c x

open Classical in
/-- The derivative as a function: the derivative where there is one, `0` elsewhere. -/
noncomputable def deriv {F : Type u} [OrderedField F] (f : F → F) (x : F) : F :=
  if h : DifferentiableAt f x then Classical.choose h else 0

/-- The `k`-th derivative. -/
noncomputable def iterDeriv {F : Type u} [OrderedField F] : Nat → (F → F) → F → F
  | 0, f => f
  | k + 1, f => deriv (iterDeriv k f)

/-- `f` has `n` derivatives at every element of `I`. -/
def TimesDifferentiableOn {F : Type u} [OrderedField F] (n : Nat) (f : F → F) (I : Set F) :
    Prop :=
  ∀ k : Nat, k < n → ∀ x : F, x ∈ I → DifferentiableAt (iterDeriv k f) x

def ContinuousOn {F : Type u} [OrderedField F] (f : F → F) (I : Set F) : Prop :=
  ∀ x : F, x ∈ I → ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ y : F, y ∈ I → abs (y - x) < δ → abs (f y - f x) < ε

/-- `I` is an interval: it contains everything between two of its elements. -/
def IsInterval {F : Type u} [OrderedField F] (I : Set F) : Prop :=
  ∀ x y z : F, x ∈ I → y ∈ I → x ≤ z → z ≤ y → z ∈ I

/-- The exponential function, by its two defining properties. -/
class HasExp (F : Type u) [OrderedField F] where
  exp : F → F
  hasDerivAt_exp : ∀ x : F, HasDerivAt exp (exp x) x
  exp_zero : exp 0 = 1
export HasExp (exp)

/-- Sine and cosine, by their defining properties. -/
class HasTrig (F : Type u) [OrderedField F] where
  sin : F → F
  cos : F → F
  hasDerivAt_sin : ∀ x : F, HasDerivAt sin (cos x) x
  hasDerivAt_cos : ∀ x : F, HasDerivAt cos (-sin x) x
  sin_zero : sin 0 = 0
  cos_zero : cos 0 = 1
export HasTrig (sin cos)

/-! # Part 2. The design -/

/-- A linear differential equation of order `n`:
`y⁽ⁿ⁾ + aₙ₋₁(x) y⁽ⁿ⁻¹⁾ + ⋯ + a₁(x) y' + a₀(x) y = b(x)`.
`coeff k` is the coefficient of the `k`-th derivative. -/
structure LinearODE (F : Type u) (n : Nat) where
  coeff : Fin n → F → F
  rhs : F → F

namespace LinearODE

/-- The left side `L(φ)`. -/
noncomputable def lhs {F : Type u} [OrderedField F] {n : Nat}
    (E : LinearODE F n) (φ : F → F) : F → F :=
  fun x => iterDeriv n φ x + finSum fun k : Fin n => E.coeff k x * iterDeriv k φ x

/-- `φ` is a solution of the equation on `I`. -/
structure HasSolutionOn {F : Type u} [OrderedField F] {n : Nat}
    (E : LinearODE F n) (φ : F → F) (I : Set F) : Prop where
  differentiable : TimesDifferentiableOn n φ I
  eq : ∀ x : F, x ∈ I → E.lhs φ x = E.rhs x

/-- The equation is homogeneous: its right side is zero. -/
def IsHomogeneous {F : Type u} [OrderedField F] {n : Nat} (E : LinearODE F n) : Prop :=
  ∀ x : F, E.rhs x = 0

/-- The homogeneous equation `L(y) = 0` that belongs to `L(y) = b`. -/
def homogeneous {F : Type u} [OrderedField F] {n : Nat} (E : LinearODE F n) : LinearODE F n :=
  { E with rhs := fun _ => 0 }

/-- The equation with constant coefficients `a` and right side `b`. -/
def const {F : Type u} {n : Nat} (a : Fin n → F) (b : F → F) : LinearODE F n where
  coeff := fun k _ => a k
  rhs := b

end LinearODE

/-- The characteristic polynomial `p(r) = rⁿ + aₙ₋₁ rⁿ⁻¹ + ⋯ + a₀`. -/
def charPoly {F : Type u} [Field F] {n : Nat} (a : Fin n → F) (r : F) : F :=
  natPow r n + finSum fun k : Fin n => a k * natPow r k

/-- Initial conditions at `point`: the values of `φ, φ', …, φ⁽ⁿ⁻¹⁾` there. -/
structure InitialCondition (F : Type u) (n : Nat) where
  point : F
  value : Fin n → F

/-- `φ` satisfies the initial conditions. -/
def InitialCondition.IsSatisfiedBy {F : Type u} [OrderedField F] {n : Nat}
    (c : InitialCondition F n) (φ : F → F) : Prop :=
  ∀ k : Fin n, iterDeriv k φ c.point = c.value k

/-- `φ` is a solution on `I` of the initial value problem. -/
structure LinearODE.HasSolutionOfIVPOn {F : Type u} [OrderedField F] {n : Nat}
    (E : LinearODE F n) (c : InitialCondition F n) (φ : F → F) (I : Set F) : Prop where
  solution : E.HasSolutionOn φ I
  point_mem : c.point ∈ I
  initial : c.IsSatisfiedBy φ

/-- The functions `φ 0, …, φ (m-1)` are linearly independent on `I`. -/
def LinearIndependentOn {F : Type u} [OrderedField F] {m : Nat}
    (φ : Fin m → F → F) (I : Set F) : Prop :=
  ∀ c : Fin m → F, (∀ x : F, x ∈ I → (finSum fun i : Fin m => c i * φ i x) = 0) →
    ∀ i : Fin m, c i = 0

/-- The Wronskian of two functions. -/
noncomputable def wronskian₂ {F : Type u} [OrderedField F] (φ₁ φ₂ : F → F) (x : F) : F :=
  φ₁ x * deriv φ₂ x - deriv φ₁ x * φ₂ x

/-! # Part 3. Tests: the statements of chapters 2 and 3 on the design -/

-- The order 2 left side is the book's, up to the `+ 0` that ends the sum.
example {F : Type u} [OrderedField F] (a₀ a₁ b φ : F → F) (x : F) :
    (LinearODE.mk (fun | 0 => a₀ | 1 => a₁) b : LinearODE F 2).lhs φ x
      = deriv (deriv φ) x + (a₀ x * φ x + (a₁ x * deriv φ x + 0)) := rfl

/-- `L(y) = y'' + a₁ y' + a₀ y` written out. -/
theorem LinearODE.lhs_two {F : Type u} [OrderedField F] (E : LinearODE F 2) (φ : F → F)
    (x : F) : E.lhs φ x = deriv (deriv φ) x + E.coeff 1 x * deriv φ x + E.coeff 0 x * φ x := by
  sorry

/-- Superposition. Coddington, chapter 2, Theorem 1 and chapter 3. -/
theorem LinearODE.hasSolutionOn_add_smul {F : Type u} [OrderedField F] {n : Nat}
    (E : LinearODE F n) (hE : E.IsHomogeneous) (φ₁ φ₂ : F → F) (I : Set F) (c₁ c₂ : F)
    (h₁ : E.HasSolutionOn φ₁ I) (h₂ : E.HasSolutionOn φ₂ I) :
    E.HasSolutionOn (fun x => c₁ * φ₁ x + c₂ * φ₂ x) I := by
  sorry

/-- `L(e^{rx}) = p(r) e^{rx}`. Coddington, chapter 2. -/
theorem LinearODE.lhs_const_exp {F : Type u} [OrderedField F] [HasExp F] {n : Nat}
    (a : Fin n → F) (b : F → F) (r x : F) :
    (LinearODE.const a b).lhs (fun t => exp (r * t)) x = charPoly a r * exp (r * x) := by
  sorry

/-- A root of the characteristic polynomial gives a solution. -/
theorem LinearODE.hasSolutionOn_exp_of_charPoly_eq_zero {F : Type u} [OrderedField F]
    [HasExp F] {n : Nat} (a : Fin n → F) (r : F) (hr : charPoly a r = 0) :
    (LinearODE.const a fun _ => 0).HasSolutionOn (fun x => exp (r * x)) Set.univ := by
  sorry

/-- A worked example: `sin` solves `y'' + y = 0` on the whole line. -/
example {F : Type u} [OrderedField F] [HasTrig F] :
    (LinearODE.const (fun | 0 => (1 : F) | 1 => 0) fun _ => 0 : LinearODE F 2).HasSolutionOn
      sin Set.univ := by
  sorry

/-- A worked initial value problem: `y'' - y = 0`, `y(0) = 1`, `y'(0) = 1` has solution
`e^x`. -/
example {F : Type u} [OrderedField F] [HasExp F] :
    (LinearODE.const (fun | 0 => (-1 : F) | 1 => 0) fun _ => 0 : LinearODE F 2).HasSolutionOfIVPOn
      ⟨0, fun _ => 1⟩ exp Set.univ := by
  sorry

/-- Uniqueness for initial value problems. Coddington, chapter 3, Theorem 1 (stated
there, proved for constant coefficients in chapter 2). -/
theorem LinearODE.ivp_unique {F : Type u} [CompleteOrderedField F] {n : Nat}
    (E : LinearODE F n) (I : Set F) (hI : IsInterval I)
    (hcoeff : ∀ k : Fin n, ContinuousOn (E.coeff k) I) (hrhs : ContinuousOn E.rhs I)
    (c : InitialCondition F n) (φ ψ : F → F)
    (hφ : E.HasSolutionOfIVPOn c φ I) (hψ : E.HasSolutionOfIVPOn c ψ I) :
    ∀ x : F, x ∈ I → φ x = ψ x := by
  sorry

/-- Existence for initial value problems. Coddington, chapter 3, Theorem 1. -/
theorem LinearODE.ivp_exists {F : Type u} [CompleteOrderedField F] {n : Nat}
    (E : LinearODE F n) (I : Set F) (hI : IsInterval I)
    (hcoeff : ∀ k : Fin n, ContinuousOn (E.coeff k) I) (hrhs : ContinuousOn E.rhs I)
    (c : InitialCondition F n) (hc : c.point ∈ I) :
    ∃ φ : F → F, E.HasSolutionOfIVPOn c φ I := by
  sorry

/-- Two solutions of a homogeneous equation of order 2 are linearly independent
exactly when their Wronskian is nonzero at one point (equivalently at every point). -/
theorem LinearODE.linearIndependentOn_iff_wronskian₂_ne_zero {F : Type u}
    [CompleteOrderedField F] (E : LinearODE F 2) (hE : E.IsHomogeneous) (I : Set F)
    (hI : IsInterval I) (hcoeff : ∀ k : Fin 2, ContinuousOn (E.coeff k) I)
    (φ₁ φ₂ : F → F) (h₁ : E.HasSolutionOn φ₁ I) (h₂ : E.HasSolutionOn φ₂ I)
    (x₀ : F) (hx₀ : x₀ ∈ I) :
    LinearIndependentOn (m := 2) (fun | 0 => φ₁ | 1 => φ₂) I ↔ wronskian₂ φ₁ φ₂ x₀ ≠ 0 := by
  sorry

/-- Every solution of a homogeneous equation of order 2 is a combination of two
linearly independent ones. -/
theorem LinearODE.exists_combination₂ {F : Type u} [CompleteOrderedField F]
    (E : LinearODE F 2) (hE : E.IsHomogeneous) (I : Set F) (hI : IsInterval I)
    (hcoeff : ∀ k : Fin 2, ContinuousOn (E.coeff k) I)
    (φ₁ φ₂ φ : F → F) (h₁ : E.HasSolutionOn φ₁ I) (h₂ : E.HasSolutionOn φ₂ I)
    (hind : LinearIndependentOn (m := 2) (fun | 0 => φ₁ | 1 => φ₂) I) (hφ : E.HasSolutionOn φ I) :
    ∃ c₁ c₂ : F, ∀ x : F, x ∈ I → φ x = c₁ * φ₁ x + c₂ * φ₂ x := by
  sorry

/-- A solution of `L(y) = b` plus a solution of `L(y) = 0` is a solution of `L(y) = b`. -/
theorem LinearODE.hasSolutionOn_add_homogeneous {F : Type u} [OrderedField F] {n : Nat}
    (E : LinearODE F n) (ψ φ : F → F) (I : Set F)
    (hψ : E.HasSolutionOn ψ I) (hφ : E.homogeneous.HasSolutionOn φ I) :
    E.HasSolutionOn (fun x => ψ x + φ x) I := by
  sorry

/-- Variation of constants for order 2, stated with no integral: `u₁` and `u₂` are
given with their derivatives. -/
theorem LinearODE.hasSolutionOn_variation₂ {F : Type u} [OrderedField F]
    (E : LinearODE F 2) (I : Set F) (φ₁ φ₂ u₁ u₂ : F → F)
    (h₁ : E.homogeneous.HasSolutionOn φ₁ I) (h₂ : E.homogeneous.HasSolutionOn φ₂ I)
    (hW : ∀ x : F, x ∈ I → wronskian₂ φ₁ φ₂ x ≠ 0)
    (hu₁ : ∀ x : F, x ∈ I → HasDerivAt u₁ (-(φ₂ x * E.rhs x) / wronskian₂ φ₁ φ₂ x) x)
    (hu₂ : ∀ x : F, x ∈ I → HasDerivAt u₂ ((φ₁ x * E.rhs x) / wronskian₂ φ₁ φ₂ x) x) :
    E.HasSolutionOn (fun x => u₁ x * φ₁ x + u₂ x * φ₂ x) I := by
  sorry

end Aim
```

</details>
