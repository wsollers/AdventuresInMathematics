/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
/-!
# Metric Spaces

Metric space axioms (positivity, symmetry, triangle inequality), open and closed balls,
boundedness, metric convergence, Cauchy sequences, and complete metric spaces.

Everything in this folder is stated with a distance and needs no topological
space, so it does not depend on `Aim/Topology`, which holds the notions that
depend only on the open sets. The two are joined by the theorem that the open
sets of a metric space form a topology; where that file lives is not settled.

The order of the material is to follow Sutherland, *Introduction to Metric and
Topological Spaces*, chapters 5 and 6. So far the file holds only `Distance`.
The design is in `architecture/spaces-and-euclidean-notes.md`.
-/

namespace Aim

universe u v

/-- A distance function on `X` valued in `R`, together with a proof that every
distance is non-negative.

The domain and codomain may live in different universes. The codomain will
normally be instantiated with the reals once they are constructed. -/
structure Distance (X : Type u) (R : Type v) [Zero R] [LE R] where
  dist : X → X → R
  dist_nonneg : ∀ x y : X, 0 ≤ dist x y

end Aim
