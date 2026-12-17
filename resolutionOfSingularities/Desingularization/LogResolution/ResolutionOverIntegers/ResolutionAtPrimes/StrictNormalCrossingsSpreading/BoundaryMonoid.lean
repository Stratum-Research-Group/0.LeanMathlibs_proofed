import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UnitMonomialRadical
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BoundaryMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarIdealPullback
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem unitMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a - b) = unitMonomial e a / unitMonomial e b := by
  rw [sub_eq_add_neg, unitMonomial_add, unitMonomial_neg, div_eq_mul_inv]

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents
