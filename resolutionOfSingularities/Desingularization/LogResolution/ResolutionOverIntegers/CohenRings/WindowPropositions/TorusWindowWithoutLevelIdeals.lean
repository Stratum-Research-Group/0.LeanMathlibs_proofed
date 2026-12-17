import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.HomogeneousChartSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumOnChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.StrictCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharPResolutionHypotheses.ResolutionHypothesesCharP
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

theorem supremumOnChartForAll : SupremumOnChartForAll.{u} :=
  ⟨fun Λ _ _ p _ κ _ _ red e m s t φ hB => MixedChartAdditivity.TiltIdealTransfer.SupremumOnChart.supremumOnChart_of_finiteNormalization Λ p κ red s t φ
    (ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB) (CompletedCoordinateChart.existsZariskiChartWithRegularLogCoordsOfFaithful Λ) (TorusQuotientLogRegularity.PolydiscEvaluation.PolydiscDataExistence.exists_lift_near_of_mem_ball_of_separated Λ) hB⟩

theorem torusWindowPropositionWithoutLevelIdeals (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) :
    TorusWindowPropositionWithoutLevelIdeals Λ p κ red s t φ :=
  supremumOnChartForAll.torusWindowProposition Λ p κ red s t φ (RelativeResolutionHypotheses.resolutionHypothesesOfCharP p κ)
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
