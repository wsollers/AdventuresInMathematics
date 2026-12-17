import Lake
open Lake DSL

package AdventuresInMathematics where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib AdventuresInMathematics where
  roots := #[`Aim, `AdventuresInMathematics]

-- Parked files: not part of `lake build`. `lake build Parked` checks them.
lean_lib Parked where
  globs := #[.submodules `Parked]

