import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.WideWindowMonomiality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartBaseChangeRelations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LogRegularFlatSpread
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.NoncompleteToricFPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UnramifiedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.WeightIdealNormPredicates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section

structure MixedCharResolutionToricHypotheses (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ] : Prop where
  ltSpread : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPairFromLogCoordinates.LogRegularFlatSpread Λ
  flatPLiftTor : ∀ (p' : ℕ) [Fact p'.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricLiftOfFlatRelativelyPerfect.{u} p'
  complRelPerf : ∀ (p' : ℕ) [Fact p'.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.AdicCompletionIsRelativelyPerfect.{u} p'
  tChartBaseC : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartBaseChangeRelations Λ
  tChartCrit : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartCriterionOfFG Λ
  exists_unramifiedChart : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.ExistsUnramifiedChartAfterLocalizing Λ
  frobeniusLiftBaseProperty : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ →
    ∀ (p' : ℕ) [Fact p'.Prime] (κ' : Type u) [Field κ'] [CharP κ' p'] (red' : Λ →+* κ') (e' m' : ℕ) (s' : Fin e' → Λ)
      (t' : Fin m' → Λ) (φ' : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.WeightIdealNormConstantAlongMoves Λ p' κ' red' s' t' φ'
  windowW : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), ResolutionHypothesesOfCharP p κ → WindowPropositionWithoutLevelIdeals Λ p κ red s t φ
  windowTW : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), ResolutionHypothesesOfCharP p κ → TorusWindowPropositionWithoutLevelIdeals Λ p κ red s t φ
  fillB : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), BaseGermFills Λ p κ red s t φ
  idealMonomialOnWideWindow : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.IdealMonomialOnTorsorResolutionOfWideWindow Λ p κ red s t φ

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
