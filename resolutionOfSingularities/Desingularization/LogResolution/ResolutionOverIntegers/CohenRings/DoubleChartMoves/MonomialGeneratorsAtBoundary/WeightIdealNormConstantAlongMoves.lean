import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.WeightIdealNormComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.HomogeneousFraction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OpenMoveTubeAndCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SchwarzOpenMove
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators

universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem weightIdealNormConstantAlongMoves_of_openMoveSymm (hR : HasOpenMoveValuationComparison Λ p κ red s t φ) (hnv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIsVariety Λ)
    (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveSymm Λ) (hO : ExistsOrbitGradedAtBoundary Λ p κ red s t φ) : WeightIdealNormConstantAlongMoves Λ p κ red s t φ :=
  weightIdealNormConstantAlongMoves_of_orbitGradedAtBoundary Λ p κ red s t φ hR (openMovePreservesTubeAndCenter_of_normalizedBlowupIsVariety Λ p κ red s t φ hnv) (existsHomogeneousFraction Λ p κ red s t φ) hS hO

theorem weightIdealNormConstantAlongMoves_of_chartAxioms (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hVr : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ) (hnv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIsVariety Λ)
    (hR : HasOpenMoveValuationComparison Λ p κ red s t φ) (hO : ExistsOrbitGradedAtBoundary Λ p κ red s t φ) : WeightIdealNormConstantAlongMoves Λ p κ red s t φ :=
  weightIdealNormConstantAlongMoves_of_openMoveSymm Λ p κ red s t φ hR hnv (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.openMoveSymm_of_chartAxioms Λ hB hVr) hO

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
