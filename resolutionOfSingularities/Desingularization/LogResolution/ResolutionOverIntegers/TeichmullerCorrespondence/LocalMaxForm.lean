import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryIdealNonUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Pointwise
universe u

variable {K : Type u} [Field K]

theorem finite_pow_of_finite {S : Set K} (hS : S.Finite) : ∀ M : ℕ, (S ^ M).Finite
  | 0 => by rw [pow_zero]; exact Set.finite_one
  | M + 1 => by rw [pow_succ]; exact Set.Finite.mul (finite_pow_of_finite hS M) hS

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
