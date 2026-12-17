import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SchwarzOpenMove
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CoherentBoundaryStability
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PullToExtensionHomogeneity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem pulledIdealContainingBoundaryPowerStable_of_chartAxioms (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties k) (hVr : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) :
    PulledIdealContainingBoundaryPowerStable k :=
  pulledIdealContainingBoundaryPowerStable_of_isCoherent k (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.pullToExtensionIsCoherentHomogeneous_of_chartAxioms k hB hG hVr hI) (closedMoveIdealNormLe_of_chartAxioms k hB hVr)
    (closedMoveSymm_of_chartAxioms k hB hVr)
end

section
variable (k : Type u) [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k}

theorem pulledIdealContainingBoundaryPowerStable_of_frobeniusLiftBase (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ) : PulledIdealContainingBoundaryPowerStable k :=
  pulledIdealContainingBoundaryPowerStable_of_chartAxioms k (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hW) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.gradingProperties k hW) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties k hW)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hW)
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma
