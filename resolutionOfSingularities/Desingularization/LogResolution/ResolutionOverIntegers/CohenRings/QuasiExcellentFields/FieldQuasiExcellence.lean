import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentFields.DiscreteValuationRingCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.OpennessRegularLocus
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusOpenFiniteType
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GenericRegularityOfFields

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

theorem gRing_of_isDedekindDomain (A : Type u) [CommRing A] [IsDedekindDomain A] [CharZero A] : IsGRing A := by
  intro P _
  rcases eq_or_ne P ⊥ with rfl | hP
  · apply isRegularAlgebra_localCompletion_of_isField
    rw [isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot]
  · have : IsDiscreteValuationRing (Localization.AtPrime P) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hP _
    have : CharZero (Localization.AtPrime P) := charZero_of_injective_algebraMap
      (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors)
    exact isRegularAlgebra_completion _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GenericRegularityOfFields
