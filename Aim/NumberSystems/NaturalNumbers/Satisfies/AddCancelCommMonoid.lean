import Aim.Algebra.Structures.Monoid
import Aim.Algebra.Structures.PointedMagmaData
import Aim.NumberSystems.NaturalNumbers.Theorems.Addition

/-!
# The natural numbers are a commutative monoid with cancellation

This is a certificate that the contract satisfies an algebraic structure.
It is stated once, for any system of natural numbers, so every
construction has it through its own certificate that it satisfies the
contract.

No field is written here. `AddCancelCommMonoid` is a bundle of six laws,
and each is already an instance:

| Law | Where it comes from |
|---|---|
| `IsAddAssoc` | `NaturalNumbers.add_assoc` |
| `IsZeroAdd` | `NaturalNumbers.zero_add` |
| `IsAddZero` | the contract's equation `a + 0 = a` |
| `IsAddComm` | `NaturalNumbers.add_comm` |
| `IsAddLeftCancel` | `NaturalNumbers.add_left_cancel` |
| `IsAddRightCancel` | `NaturalNumbers.add_right_cancel` |

The certificate assumes `[NaturalNumberAddition N]`, the addition layer
of the contract, because the six laws use nothing about `*` or the order.
`NaturalNumbers N` extends that class, so every system of natural numbers
has the certificate.

The `+` and the `0` of the bundle are the contract's own. The bundles
under this one (`AddCommMonoid`, `AddMonoid`, `AddSemigroup`) follow from
it, because each bundle extends the one below.

This certificate is as proved as the theorems it cites. While a theorem in
`Theorems/Addition.lean` is an open exercise, so is this.
-/

namespace Aim

universe u

/-- Any system of natural numbers is a commutative monoid under `+` in
which a summand can be cancelled on the left and on the right. -/
instance {N : Type u} [NaturalNumberAddition N] : AddCancelCommMonoid N :=
    { }

/-- The same zero and addition displayed as a tuple. -/
def naturalAdditiveMonoid (N : Type u) [NaturalNumberAddition N] : PointedMagmaData :=
    PointedMagmaData.ofTuple ⟨N, 0, (· + ·)⟩

/-- Transfer the existing laws of natural number addition to the tuple. -/
theorem naturalAdditiveMonoid_isMonoid (N : Type u) [NaturalNumberAddition N] :
    (naturalAdditiveMonoid N).IsMonoid := by
    sorry

end Aim
