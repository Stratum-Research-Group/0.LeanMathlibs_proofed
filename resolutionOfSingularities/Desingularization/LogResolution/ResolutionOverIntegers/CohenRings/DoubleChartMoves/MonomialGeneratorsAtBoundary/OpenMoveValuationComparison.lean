import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.ValuationComparisonOfReading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.ReadingModAdicPower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.MoveLiftUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OpenMoveTubeAndCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.TubePointSetup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SchwarzOpenMove
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FormalEtaleLifts.FormalEtaleLiftCriteria
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase)

universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem readingHypotheses : ReadingHypotheses Λ p κ red s t φ := by
  intro hW K K' _ _ _ _ _ _ _ _ F₀ N j X' V hT O _ _ _ Vp hAC hCy hS
  refine ⟨existsTeichmullerLift_of_standingHypotheses p F₀ X' V Vp N hAC hS, ?_, untiltNorm_eq_one_of_isUnit_mod_monomial p F₀ N X' V Vp,
    untiltNorm_reading_mod_adicIdeal_pow p F₀ N X' V Vp, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts.moveLiftUnique_of_formalEtaleLiftUnique Vp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormalEtaleLiftUniqueness.formalEtaleLiftUnique p)⟩
  exact openMove_comparison_of_monicPolynomialsHaveRoots p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.PolydiscDataExistence.exists_lift_near_of_mem_ball_of_separated Λ)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hW) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hW) F₀ N X' V Vp hT.2 hAC hCy

theorem hasOpenMoveValuationComparison : HasOpenMoveValuationComparison Λ p κ red s t φ := fun hW =>
  hasOpenMoveValuationComparison_of_readingHypotheses Λ p κ red s t φ (readingHypotheses Λ p κ red s t φ)
    (openMovePreservesTubeAndCenter_of_normalizedBlowupIsVariety Λ p κ red s t φ
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hW (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hW)))
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.openMoveSymm_of_chartAxioms Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hW) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hW)) hW

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
