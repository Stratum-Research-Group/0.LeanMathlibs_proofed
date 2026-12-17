import Comparator.Statements

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The Formal Conjectures statement of resolution of singularities in positive characteristic. -/
theorem resolution_of_singularities (k : Type u) [Field k] [PerfectField k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {X : Scheme.{u}} (sX : Scheme.Hom X (Spec (.of k))) [IsIntegral X]
    [LocallyOfFiniteType sX] [QuasiCompact sX] [IsSeparated sX] :
    Scheme.HasResolution sX := by
  sorry

/-- The arithmetic analogue over the integers, with a regular source. -/
theorem resolution_of_singularities_over_integers {X : Scheme.{u}}
    (sX : Scheme.Hom X (Spec (.of (ULift.{u} ℤ)))) [IsIntegral X]
    [LocallyOfFiniteType sX] [QuasiCompact sX] [IsSeparated sX] :
    X.HasRegularResolution := by
  sorry

end AlgebraicGeometry
