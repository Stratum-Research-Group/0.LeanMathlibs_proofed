import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RadiusTorsorFrame
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeInNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeBlowupIdealHomogeneity
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ProdAffineSpaceNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ProductAffineSpaceNormality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RadiusTorsorValuativeCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
universe u

section
variable (k : Type u) [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialBlowupOpens.radiusTorsorOpenInMonomialBlowup_of_finiteNormalization (hB : FrobeniusLiftBase k p κ red s t φ) (hFN : FiniteNormalization k) : RadiusTorsorOpenInMonomialBlowup k :=
  haveI := hB.isNoetherianRing_of_frobeniusLiftBase
  radiusTorsorOpenInMonomialBlowup_of_torsorIdeal k (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties k hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hB)
    (radiusTorsorOpenInBlowupOfTorsorIdeal_of_valuativeCriterion k (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties k hB) (BlowupFoundationsOfFrobeniusLift.valuativeCriterion k hB) (BlowupFoundationsOfFrobeniusLift.integralClosureProperties k hB) (BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hB)
      (BlowupFoundationsOfFrobeniusLift.gradingProperties k hB) (BlowupFoundationsOfFrobeniusLift.normalizationFinite k hB hFN))
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
