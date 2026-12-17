import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BallVanishingHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.TorsorBallChartHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ChartAndWindowHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.TorusWindowWithoutLevelIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorBallChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CenterIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermFilling
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.MixedCharResolutionOfToricHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatSpreadOfLogRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.UnramifiedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricLiftOfFlatRelativelyPerfect
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.AdicCompletionRelativelyPerfect
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricResolutionOfFlatSpreadAndToricLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricResolutionOfFlatSpread
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharPResolutionHypotheses.ResolutionHypothesesCharP
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BallVanishingHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem radiusTorsorBlowupIsLogRegular_of_withBallVanishing (hI : MixedCharResolutionHypothesesWithBallVanishing p κ) (hB : FrobeniusLiftBase Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.RadiusTorsorBlowupIsLogRegular Λ p red s t φ :=
  LogPrincipalizationNearBoundary.radiusTorsorBlowupIsLogRegular_of_frobeniusLiftBase Λ p κ red s t φ hB Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u}
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.UnramifiedChart.existsUnramifiedChartAfterLocalizing Λ) (hI.tChartCrit Λ red e m s t φ hB)

theorem gaussPointStabilityAndGluingProperties_of_withBallVanishing (hI : MixedCharResolutionHypothesesWithBallVanishing p κ) (hB : FrobeniusLiftBase Λ p κ red s t φ) : GaussPointStabilityAndGluingProperties Λ p κ red s t φ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointStabilityAndDescent.gaussPointStabilityAndGluingProperties_of_baseChangeRelations Λ p κ red s t φ hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LocalTiltPresentation.localTiltExists Λ)
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u}
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.existsToricChartOfPrincipal_of_flatSpread (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogCoordinateNeighborhood.logRegularFlatSpread Λ))
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.toricChartBaseChange_of_isLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.toricChartBaseChangeRelations_of_isLocalRing (hI.frobeniusLiftBaseProperty Λ red e m s t φ hB)
    (hI.tChartCrit Λ red e m s t φ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.UnramifiedChart.existsUnramifiedChartAfterLocalizing Λ)

theorem fillingProperty_of_withBallVanishing (hI : MixedCharResolutionHypothesesWithBallVanishing p κ) : BaseGermFills Λ p κ red s t φ :=
  BaseGermFilling.baseGermFills_of_frobeniusLiftBase Λ p κ red s t φ (fun _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogCoordinateNeighborhood.logRegularFlatSpread Λ) (gaussPointStabilityAndGluingProperties_of_withBallVanishing Λ p κ red s t φ hI)
    (radiusTorsorBlowupIsLogRegular_of_withBallVanishing Λ p κ red s t φ hI) (hI.windowW Λ red e m s t φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RelativeResolutionHypotheses.resolutionHypothesesOfCharP p κ))
    (hI.ballVanish Λ red e m s t φ)

theorem orderCondition_of_withBallVanishing (hI : MixedCharResolutionHypothesesWithBallVanishing p κ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.IdealMonomialOnTorsorResolutionOfWideWindow Λ p κ red s t φ :=
  BaseGermFilling.orderBound_of_frobeniusLiftBase Λ p κ red s t φ (fun _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogCoordinateNeighborhood.logRegularFlatSpread Λ) (hI.torsorBallChart Λ red e m s t φ)
end

section
variable (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ]

theorem mixedCharResolutionToricHypotheses_of_withBallVanishing (hI : MixedCharResolutionHypothesesWithBallVanishing p κ) : MixedCharResolutionToricHypotheses p κ where
  ltSpread := fun Λ _ _ _ _ _ _ _ _ _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogCoordinateNeighborhood.logRegularFlatSpread Λ
  flatPLiftTor := fun p' _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricLiftRelativelyPerfect.existsToricLiftOfFlatRelativelyPerfect p'
  complRelPerf := fun p' _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.CompletionRelativelyPerfect.adicCompletionIsRelPerf p'
  tChartBaseC := fun _ _ _ _ _ _ _ _ _ _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.toricChartBaseChangeRelations_of_isLocalRing
  tChartCrit := hI.tChartCrit
  exists_unramifiedChart := fun Λ _ _ _ _ _ _ _ _ _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.UnramifiedChart.existsUnramifiedChartAfterLocalizing Λ
  frobeniusLiftBaseProperty := hI.frobeniusLiftBaseProperty
  windowW := hI.windowW
  windowTW := hI.windowTW
  fillB := fun Λ _ _ red _ _ s t φ => fillingProperty_of_withBallVanishing Λ p κ red s t φ hI
  idealMonomialOnWideWindow := fun Λ _ _ red _ _ s t φ => orderCondition_of_withBallVanishing Λ p κ red s t φ hI

theorem hypothesesWithBallVanishing_of_withoutBallVanishing (hI : MixedCharResolutionHypothesesWithTorsorBallChart p κ) : MixedCharResolutionHypothesesWithBallVanishing p κ where
  tChartCrit := hI.tChartCrit
  frobeniusLiftBaseProperty := hI.frobeniusLiftBaseProperty
  windowW := hI.windowW
  windowTW := hI.windowTW
  ballVanish := fun Λ _ _ red _ _ s t φ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.VanishingOnBall.eqZeroOfVanishesOnBall_cubeTower Λ p κ red s t φ
  torsorBallChart := hI.torsorBallChart

theorem mixedCharResolutionToricHypotheses_of_withoutBallVanishing (hI : MixedCharResolutionHypothesesWithTorsorBallChart p κ) : MixedCharResolutionToricHypotheses p κ :=
  mixedCharResolutionToricHypotheses_of_withBallVanishing p κ (hypothesesWithBallVanishing_of_withoutBallVanishing p κ hI)

theorem hypothesesWithoutBallVanishing_of_withoutWindow (hI : MixedCharResolutionChartAndWindowHypotheses p κ) : MixedCharResolutionHypothesesWithTorsorBallChart p κ where
  tChartCrit := hI.tChartCrit
  frobeniusLiftBaseProperty := hI.frobeniusLiftBaseProperty
  windowW := hI.windowW
  windowTW := fun Λ _ _ red _ _ s t φ _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.torusWindowPropositionWithoutLevelIdeals Λ p κ red s t φ
  torsorBallChart := fun Λ _ _ red _ _ s t φ _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.radiusTorsorBallChart Λ p κ red s t φ

theorem mixedCharResolutionToricHypotheses_of_withoutWindow (hI : MixedCharResolutionChartAndWindowHypotheses p κ) : MixedCharResolutionToricHypotheses p κ :=
  mixedCharResolutionToricHypotheses_of_withoutBallVanishing p κ (hypothesesWithoutBallVanishing_of_withoutWindow p κ hI)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BallVanishingHypotheses
