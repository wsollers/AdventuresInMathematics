import Aim.Algebra.Structures.Monoid
import Aim.Algebra.Arithmetic.Multiplication.PointedMagma
import Aim.NumberSystems.NaturalNumbers.Theorems.Multiplication

/-!
# The natural numbers are a commutative monoid under multiplication

This is a certificate that the contract satisfies an algebraic structure,
and the twin of `Satisfies/AddCancelCommMonoid.lean`. It is stated once, for
any system of natural numbers.

No field is written here. `CommMonoid` is a bundle of four laws, and each is
already an instance:

| Law | Where it comes from |
|---|---|
| `IsMulAssoc` | `NaturalNumbers.mul_assoc` |
| `IsOneMul` | `NaturalNumbers.one_mul` |
| `IsMulOne` | `NaturalNumbers.mul_one` |
| `IsMulComm` | `NaturalNumbers.mul_comm` |

Addition has a cancellative monoid and multiplication does not, because
`0 * 1 = 0 * 2`. Every number except `0` can be cancelled; the statements are
`NaturalNumbers.mul_left_cancel₀` and `NaturalNumbers.mul_right_cancel₀`.

The `*` and the `1` of the bundle are the contract's own. Nothing here says
how `*` and `+` act together.
-/

namespace Aim

universe u

/-- Any system of natural numbers is a commutative monoid under `*`. -/
instance {N : Type u} [NaturalNumberMultiplication N] : CommMonoid N :=
    { }

/-- The same one and multiplication displayed as a tuple:
`(N, 1, multiplication N)`, the pointed magma of any type with `1` and `*`,
taken at `N`. -/
def naturalMultiplicativeMonoid (N : Type u) [NaturalNumberMultiplication N] :
    PointedMagmaData :=
    multiplicativePointedMagma N

/-- Transfer the existing laws of natural number multiplication to the
tuple. -/
theorem naturalMultiplicativeMonoid_isMonoid (N : Type u) [NaturalNumberMultiplication N] :
    (naturalMultiplicativeMonoid N).IsMonoid := by
    sorry

end Aim
