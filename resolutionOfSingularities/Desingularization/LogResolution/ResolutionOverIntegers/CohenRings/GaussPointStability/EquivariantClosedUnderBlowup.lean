import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantClosureOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricExtensionFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RadiusTorsorValuativeCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e mt : ℕ} {s : Fin e → Λ} {t : Fin mt → Λ} {φ : Λ →+* Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.cubeIsFrameOverBase_of_existsCubeFrame (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsCubeFrame Λ t) :
    CubeIsFrameOverBase Λ t :=
  cubeIsFrameOverBase_of_toricExtensionIsVariety Λ t hC (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN) (BlowupFoundationsOfFrobeniusLift.toricExtensionIsVariety Λ hB hFN)
    (cubeOpenInMonomialBlowup_of_cubeOpenInBlowupOfCubeIdeal Λ (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB)
      (blowupProperty_of_chartAxioms Λ (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.integralClosureProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN)
        (BlowupFoundationsOfFrobeniusLift.toricExtensionGradingExists Λ hB) (BlowupFoundationsOfFrobeniusLift.toricExtensionIsVariety Λ hB hFN)))

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
