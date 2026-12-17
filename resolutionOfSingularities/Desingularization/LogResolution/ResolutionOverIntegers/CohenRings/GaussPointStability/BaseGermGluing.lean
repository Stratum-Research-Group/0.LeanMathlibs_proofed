import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.FiniteProductStability
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogBlowupEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GeometricInputs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LevelIdealRescaling
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FiniteIdealProduct
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MixedCharacteristicHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.WeightedSumModel
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ReductionsToLocalTilt
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k)

theorem baseGermGlues_of_equivariance_of_locallyEquivalent (HS : LogBlowupEquivariance.EquivarianceForAllFaithfulBases k p κ red s t φ) (HL : LogRegularLocalStatement.LocalStatementForAllBases k p κ red s t φ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermGlues k p κ red s t φ := by
  intro hW K _ _ _ O _ _ _ V B T h hV hB
  exact StableModelGluing.germ_glue_of_pointwiseGlue h (StableModelGluing.pointwiseGlue_of_gluingCondition h (StableModelGluing.gluingCondition_of_stepEq_of_local h (HS hW K O V B T h hV hB)
    (HL hW K O V B T h hV hB)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ReductionsToLocalTilt
