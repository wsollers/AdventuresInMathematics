# Aim–Mathlib validation

This independent Lake package checks selected correspondences between the
project-owned undergraduate mathematics library and Mathlib. Nothing in `Aim/`
imports this package or Mathlib.

What is checked now:

- **Typed sets.** The [set comparison](AimMathlibValidation/Set.lean) checks
  round trips between the certified default and Mathlib, membership,
  inclusion, empty and universal sets, binary union and intersection,
  difference, complement, and indexed, bounded and collection unions and
  intersections.
- **Natural numbers.** `AimMathlibValidation/NaturalNumbers.lean` shows that
  the `0`, `1`, successor, `+`, `*`, `≤` and `<` of the project's contract,
  read on `Aim.LeanNat`, are the ones Mathlib uses on `ℕ`. It then states
  each theorem proved from the contract again on `ℕ`, in Mathlib's notation,
  and compares it with the theorem of the same content in Lean's core
  library and in Mathlib.
- **Any system of natural numbers.**
  `AimMathlibValidation/NaturalNumbersIsomorphism.lean` states that every
  type satisfying the project's contract is `ℕ` relabelled, and carries
  theorems of `ℕ` to an arbitrary `N`. The maps between `ℕ` and `N` and the
  theorems that they respect `0`, `1`, the successor, `+`, `*`, `≤` and `<`
  are in the project itself
  (`Aim/NumberSystems/NaturalNumbers/Theorems/LeanNatCast.lean`); this file
  uses them. It also records that a literal from `2` upward in a project
  type is read Mathlib's way in this package, and proves that the two
  readings are equal.

Together the last two give both directions: a theorem proved from the
contract holds on Mathlib's `ℕ`, and a theorem about `ℕ` holds on every
system.

Every proof in this package is written out; it has no exercises.

Build the core project from the repository root:

```bash
lake build
```

Build the optional validation package separately:

```bash
cd validation/mathlib
lake build
```
