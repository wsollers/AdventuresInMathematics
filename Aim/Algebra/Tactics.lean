/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Common.Tactics
import Aim.Common.AimTactic
import Aim.Algebra.Arithmetic.Addition.Rules
import Aim.Algebra.Arithmetic.Subtraction.Rules
import Aim.Algebra.Arithmetic.Multiplication.Rules
import Aim.Algebra.Arithmetic.Multiplication.NumeralRules
import Aim.Algebra.Arithmetic.Division.Rules
import Aim.Algebra.Arithmetic.AbsoluteValue.Rules
import Aim.Algebra.Theorems.OrderedField.Order.Rules

/-!
# Algebra tactics

Import this module for `nth_rw`, `push_neg`, and the Aim proof tactics,
including `aim_algebra` and `expand_products`. It loads the registered
arithmetic and order rules and the numeral lemmas used for side conditions.
-/
