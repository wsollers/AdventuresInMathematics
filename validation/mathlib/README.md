# Aim–Mathlib validation

This independent Lake package checks selected correspondences between the
project-owned undergraduate mathematics library and Mathlib. Nothing in `Aim/`
imports this package or Mathlib.

What is checked now:

- **Typed sets.** A smoke test: `Aim.Set` and Mathlib's `Set` share the
  predicate representation.
- **Natural numbers.** `AimMathlibValidation/NaturalNumbers.lean` shows that
  the `0`, `1`, successor, `+`, `*`, `≤` and `<` of the project's contract,
  read on `Aim.LeanNat`, are the ones Mathlib uses on `ℕ`. It then states
  each theorem proved from the contract again on `ℕ`, in Mathlib's notation,
  and compares it with the theorem of the same content in Lean's core
  library and in Mathlib.
- **Any system of natural numbers.**
  `AimMathlibValidation/NaturalNumbersIsomorphism.lean` shows that every
  type satisfying the project's contract is `ℕ` relabelled: `fromNat N` and
  `toNat N` go between `ℕ` and `N`, each undoes the other, and they respect
  `0`, `1`, the successor, `+`, `*`, `≤` and `<`. It then carries theorems
  of `ℕ` to an arbitrary `N`.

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
