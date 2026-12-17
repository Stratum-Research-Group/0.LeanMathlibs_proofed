import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrameTrivialMovesExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrameOverBaseExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.InvertibleMonomialPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltProductDataPrimeBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartOfCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.GradedDoubleChartCoverOfTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartDimension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ChartExponentOfVanishing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.UnramifiedOverlapTaylorMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.UnramifiedOverlapChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.OverlapLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TiltPointRestriction.CompatibleReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ChartResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartMixedCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.TrivialMoveDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SupremumConstancyAlongOpenMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TiltPointRestriction.DictionaryInputWithoutBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.IntegralChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.PerfectCompleteValuationTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.UntiltPointCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ClosedBallOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FiniteNormalizationCase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.TubePointSetup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] [Desingularization.LogResolution.FFiniteCharPos κ]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem existsTiltFrameTrivialMoves_of_tiltWithProductStructure (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFL : ∀ (p : ℕ) [Fact p.Prime], FlatPAdicLiftExists.{u} p)
    (hHom : HomogeneousChartData.ExistsHomogeneousChartData Λ)
    (hTilt : haveI := hB.isNoetherianRing_of_frobeniusLiftBase; ∀ (red : Λ →+* κ) {e mt : ℕ} (s : Fin e → Λ) (t : Fin mt → Λ) (φ : Λ →+* Λ)
      (hB : FrobeniusLiftBase Λ p κ red s t φ), ExistsTiltWithProductStructure Vp Λ hB) : ExistsTiltFrameWithMonomialPullbackTrivialMoves Vp Λ κ :=
  haveI := hB.isNoetherianRing_of_frobeniusLiftBase
  have hFN := ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  existsTiltFrameWithMonomialPullbackTrivialMoves_of Vp Λ κ ((ChartFractions.DictionaryWithoutBase.existsDictionaryInputWithoutBase_iff_trivialMoves Vp Λ κ).1 (ChartFractions.DictionaryWithoutBase.dictionaryInputWithoutBaseOfGradedCharts_of_isNoetherianRing Vp Λ κ hTilt (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.frameOfHomogeneousOpen Λ hB hFN)
      (TiltCorrespondence.TiltCorrespondence.openModelHasQuasiProjectiveSections_of_finiteNormalization Λ hB hFN)
      (fun red _ _ s t φ => MixedChartAdditivity.GradedChartHypotheses.existsGradedChartAt Λ p κ red s t φ (ChartDistance.ChartDistanceBallPoints.existsGradedStrictChartWithDimension_of_homogeneousData hFL hHom))
      (ChartDistance.ChartDistanceBallPoints.zariskiChartRankAtCenterPoints Λ) (tiltProductDataExists_of_existsTiltWithProductStructure Vp Λ κ) (tiltChart_of_cover Vp Λ κ (existsFiniteGradedDoubleChartCover Vp Λ κ) productChart_exists (existsChartResidueMapOfResidueChar Vp Λ κ))
      (tiltChartDim Vp Λ κ) (tiltChartMixedDataNonempty Vp Λ κ) (existsUnramifiedOverlapChart_of_existsOverlapLocalization Vp Λ κ (ChartGluingConditions.existsOverlapLocalization p)) (existsUnramifiedOverlapTaylorMap_of_existsOverlapLocalization Vp Λ κ (ChartGluingConditions.existsOverlapLocalization p))
      (chartExponentEqTiltExponentOfVanishing Vp Λ κ) (ChartFractions.DictionaryWithoutBase.liesOver_iff_hasCompatibleReduction Vp Λ κ) (ChartFractions.PointsOverCharts.existsPointOverOnChart_perfectCompleteValuation Vp Λ κ) (ChartFractions.PointsOverCharts.UntiltPointCenter.untiltPointCenter Vp Λ κ)
      (ChartFractions.PointsOverCharts.existsIntegralChart Vp κ)))
    (MixedChartAdditivity.MoveBallCorrespondence.existsDictionaryOfTrivialMoveInput Vp Λ κ (PolydiscEvaluation.PolydiscDataExistence.exists_lift_near_of_mem_ball_of_separated Λ)) (invertibleMonomialPullbackIsMonomial_of_perfectRing Vp Λ κ)
    (ChartDistance.ChartDistanceBallPoints.existsDeltaAtBoundaryPoints p Λ κ) (ChartDistance.ChartDistanceBallPoints.existsGradedStrictChartOfNatCastNeZero_of_homogeneousData hFL hHom)

omit [Desingularization.LogResolution.FFiniteCharPos κ] in
theorem supTConstAlongOpenMoves_of_gradedLocalExpansion (hTau : MixedChartAdditivity.GradedChartHypotheses.GradedLocalExpansionDataExistsOfWindow Λ p κ red s t φ) : MixedChartAdditivity.TiltIdealTransfer.SupTConstAlongOpenMovesOfLevel Λ p κ red s t φ :=
  MixedChartAdditivity.GradedChartHypotheses.MoveInvariantSupremum.supTConstAlongOpenMovesOfLevel_of_gradedData Λ p κ red s t φ (PolydiscEvaluation.PolydiscDataExistence.exists_lift_near_of_mem_ball_of_separated Λ) (MixedChartAdditivity.TiltIdealTransfer.PrimeCoordinateClosedBall.coordIsUnitOrPrime Λ) hTau

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
