/-!
### Lean 4 Declaration Anatomy: Theorems & Definitions

#### 1. Theorem Declaration (`theorem` / `lemma` / `proposition`)
A theorem states a proposition (`Prop`) after `:` and supplies a proof after `:=`[cite: 1, 2, 5, 8].

```lean
theorem theoremName {Carrier : Type u} [TypeclassInst Carrier] (x y : Carrier) (h : Premise x y) : TargetProp x y := by
--┬──── └─────┬─────┘ └────────┬───────┘ └───────────┬───────────┘ └───────┬──────┘ └────────┬───────┘   └──────┬──────┘ └─┬┘
--│           │                │                     │                     │                 │                  │          │
--│           │                │                     │                     │                 │                  │          └─ 8. Proof Mode (`by` for tactics, or direct term)
--│           │                │                     │                     │                 │                  └─ 7. Target Goal / Claim (`Prop` to prove)
--│           │                │                     │                     │                 └─ 6. Explicit Hypotheses / Premises (`Prop`)
--│           │                │                     │                     └─ 5. Explicit Arguments / Domain Objects
--│           │                │                     └─ 4. Typeclass Constraints (synthesized automatically)
--│           │                └─ 3. Implicit Arguments (inferred from context)
--│           └─ 2. Theorem Identifier / Name
--└─ 1. Declaration Keyword (`theorem`, `lemma`, `proposition`, `corollary`)

  -- Proof body goes here (tactics or proof term)
  sorry


def definitionName {Carrier : Type u} [TypeclassInst Carrier] (x : Carrier) (X : Set Carrier) : ReturnType :=
--┬ └──────┬───────┘ └────────┬───────┘ └───────────┬───────────┘ └──────┬──────┘ └───────┬───────┘   └────┬─────┘ └┬┘
--│        │                  │                     │                    │                │                │        │
--│        │                  │                     │                    │                │                │        └─ 8. Assignment Operator
--│        │                  │                     │                    │                │                └─ 7. Return Type / Universe Sort (`Type u` or `Prop`)
--│        │                  │                     │                    │                └─ 6. Explicit Argument 2
--│        │                  │                     │                    └─ 5. Explicit Argument 1
--│        │                  │                     └─ 4. Typeclass Constraints (synthesized automatically)
--│        │                  └─ 3. Implicit Arguments (inferred from context)
--│        └─ 2. Definition Identifier / Name
--└─ 1. Declaration Keyword (`def`, or `abbrev` for transparent unfolding)

  bodyExpression
--└─────┬──────┘
--      └─ 9. Value / Definition Body (expression of type `ReturnType`)
-/
