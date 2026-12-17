import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.OpenCoverLinkedChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.ChartGluing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.BaseChartBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.TiltCoordPrimality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.ProductChartFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.ComponentEquations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.ProductChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.OpenMovePointOnLinkedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedExpansionOfKernel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TransitionMatrices
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.IdentityLogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.TubePointSetup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChartExistence
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure NaturalCoverAndOpenMoveCharacterization (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] : Prop where
  nat : NaturalCoverAndMonoRigidCover Vp Λ kb
  om : OpenMoveCharacterizationOnLinkedChartProductData Vp Λ kb

theorem existsTiltFrameOverBase_of_naturalCoverAndOpenMoves (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
    (hFL : ∀ (p : ℕ) [Fact p.Prime], FlatPAdicLiftExists.{u} p) (hHom : HomogeneousChartData.ExistsHomogeneousChartData Λ)
    (hTilt : ∀ [IsNoetherianRing Λ] (red : Λ →+* kb) {e mt : ℕ} (s : Fin e → Λ) (t : Fin mt → Λ) (φ : Λ →+* Λ)
      (hB : FrobeniusLiftBase Λ p kb red s t φ), ExistsTiltWithProductStructure Vp Λ hB) (H : NaturalCoverAndOpenMoveCharacterization Vp Λ kb) : ExistsTiltFrameWithMonomialPullbackOverBase Vp Λ kb :=
  have hR := TorusQuotientLogRegularity.PolydiscEvaluation.PolydiscDataExistence.exists_lift_near_of_mem_ball_of_separated Λ
  existsLinkedChartData_of_openCover Vp Λ kb ⟨hTilt, H.nat, existsGradedExpansionDataOfKerLe Λ, ChartFractions.ProductChartStructure.baseChartMeetsBoundary Vp Λ, ChartFractions.BaseChartTransition.LocalBaseTransition.existsLocalBaseTransition Λ,
    ChartFractions.BaseChartTransition.LocalBaseTransition.baseMovesCloseUnique Λ hR, ChartFractions.BaseChartTransition.LocalBaseTransition.baseMovesCloseSymmTrans Λ hR, ChartFractions.BaseChartTransition.isBaseTransitionMatrixOne Λ,
    ChartFractions.BaseChartTransition.LocalBaseTransition.existsCloseLiftOfSimilarMoves Λ hR, ChartFractions.BaseChartTransition.LocalBaseTransition.identityPrincipleOnDVRLikePoints Vp kb, existsTransitionMatrices Vp Λ kb,
    ChartFractions.ProductChartStructure.productChartDataExists Vp Λ kb, ChartFractions.ProductChartStructure.tiltCoordPrimeOrUnitOnProductChart Vp Λ kb, ChartFractions.ProductChartStructure.existsFrameOnProductCharts Vp Λ kb, ChartFractions.ProductChartStructure.allComponentEquationsCompatible Vp Λ kb,
    ChartFractions.PointsOverCharts.existsOpenMovePointOnLinkedChart Vp Λ kb, H.om, ChartDistance.ChartDistanceBallPoints.existsGradedStrictChartOfNatCastNeZero_of_homogeneousData hFL hHom, hR⟩
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
