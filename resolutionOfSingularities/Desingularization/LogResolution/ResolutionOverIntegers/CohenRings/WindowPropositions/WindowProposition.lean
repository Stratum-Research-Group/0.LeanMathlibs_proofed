import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.HomogeneousChartSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedChartsCoverBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.OpenMoveCharacterization
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.SupremumOnChartForAll
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
variable (H : SupremumOnChartForAll.{u}) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
  [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
include H
theorem windowProposition : ResolutionHypothesesOfCharP p κ → WindowPropositionWithoutLevelIdeals Λ p κ red s t φ :=
  letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p
  have hH := ChartDistance.ChartDistanceBallPoints.existsGradedStrictChartWithDimension_of_homogeneousData H.liftedNormChartSupremumHypotheses.flatPAdicLiftExists (H.existsHomogeneousChartData Λ)
  windowProposition_of_liftedNormChartSupremum Λ p κ red s t φ H.liftedNormChartSupremumHypotheses (H.existsTiltWithProductStructureOfAlgClosed Λ p κ)
    (fun _ _ _ _ Vp => ⟨MixedChartAdditivity.GradedChartHypotheses.AwayPullback.naturalCoverAndMonoRigidCover Λ p κ Vp hH, ChartFractions.PointsOverCharts.openMoveCharacterization Vp Λ κ⟩)
    (MixedChartAdditivity.GradedChartHypotheses.AwayPullback.naturalChartsCoverOfStandardHyp Λ p κ red s t φ hH)
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.SupremumOnChartForAll
