import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.JacobianCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAppend
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

theorem baseModPHasPBasis (p : ℕ) [Fact p.Prime] : PolydiscFrobeniusLift.BaseModPHasPBasis.{u} p := by
  intro Λ κ _ _ _ _ red e m s t φ hB
  exact (isPBasisPair_append_of_frobeniusLiftBase hB).2.2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
