import Aim.Relations.Functions.Interface.Function

/-!
# Mappings

A mapping of A into B is a function with those specified endpoints.
Bourbaki, *Theory of Sets*, II, §3, no. 4, p. 81.
-/

namespace Aim

universe u v

abbrev Mapping {X : Type u} {Y : Type v} [SetModel X] [SetModel Y]
    [SetModel (X × Y)] (A : Set X) (B : Set Y) :=
    Function A B

namespace Mapping

-- Export constructors only. Field notation unfolds the abbreviation
-- to find the operations and projections in the Function namespace.
export Function (ofLean ofMapsTo ofSubtype ofCertified ofGraph ofTuple ofCorrespondence id)

/-- Construct the inverse mapping from bijectivity. The inverse
correspondence is available unconditionally via f.toCorrespondence.inverse. -/
noncomputable abbrev inverse {X : Type u} {Y : Type v} [SetModel X] [SetModel Y]
    [SetModel (X × Y)] [SetModel (Y × X)] {A : Set X} {B : Set Y}
    (f : Mapping A B) (h : f.Bijective) : Mapping B A :=
    Function.inverse f h

end Mapping
end Aim
