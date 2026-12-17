import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrameOverBaseExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.MonoRigidCoverDictionaryInput
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedTiltCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductAtlasExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.PurelyTranscendentExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TranslatedCoordinateAtlas
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ChartExponentOfVanishing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.InvertibleMonomialPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.TrivialMoveDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartDimension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousTiltChartOfCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousDoubleChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ChartResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltProductDataPrimeBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.OverlapLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TiltPointRestriction.CompatibleReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.PerfectCompleteValuationTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.IntegralChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.UntiltPointCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BoundaryPointDelta
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ZariskiChartRank
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.OpenModelQuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TorsorAlgebraChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.PointExtensionOnCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.LinkedChartGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CompatibleComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.LocalizationPowerSeriesMaps
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.BasisConditionOfLiesUnder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.LinkedChartGeometryCondition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.SourceCompatibility
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TargetCompatibility
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.UnderlyingPointTransport
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.UnderlyingPointExistence
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure OpenExistenceHypotheses (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] : Prop where
  tilt : ∀ [IsNoetherianRing Λ] (red : Λ →+* kb) {e mt : ℕ} (s : Fin e → Λ) (t : Fin mt → Λ) (φ : Λ →+* Λ)
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ), ExistsTiltWithProductStructure Vp Λ hB
  nat : NaturalCoverAndMonoRigidCover Vp Λ kb
  tauExt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ExistsGradedExpansionDataOfKerLe Λ
  bb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.BaseChartMeetsBoundary Vp Λ
  jLoc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple.ExistsLocalBaseTransition Λ
  mci : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple.BaseMovesCloseUnique Λ
  mct : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple.BaseMovesCloseSymmTrans Λ
  jId : IsBaseTransitionMatrixOne Λ
  qc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple.ExistsCloseLiftOfSimilarMoves Λ
  identityPrincipleOnDVRPoints : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple.IdentityPrincipleOnDVRLikePoints.{u, u} Vp kb
  rho : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ExistsTransitionMatrices Vp Λ kb
  existsChartData : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ProductChartDataExists Vp Λ kb
  hpr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.TiltCoordPrimeOrUnitOnProductChart Vp Λ kb
  fry : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ExistsFrameOnProductCharts Vp Λ kb
  lab : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.AllComponentEquationsCompatible Vp Λ kb
  pt : ExistsOpenMovePointOnLinkedChart Vp Λ kb
  om : OpenMoveCharacterizationOnLinkedChartProductData Vp Λ kb
  gradedStrictChart : ExistsGradedStrictChartOfNatCastNeZero Λ
  read : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ

theorem existsLinkedChartData_of_openCover (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] (H : OpenExistenceHypotheses Vp Λ kb) : ExistsTiltFrameWithMonomialPullbackOverBase Vp Λ kb := by
  intro red m t K₀ KV _ _ _ _ _ _ _ _ F₀ l X' V Tv r₀ N hred
  obtain ⟨e, s, φ, hB⟩ := id hred
  have := hB.isNoetherianRing_of_frobeniusLiftBase
  have hFN := ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p kb Λ red e m s t φ hB
  have hYF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ProductAtlasExistsOfBaseMeetsBoundary Vp Λ kb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.productAtlasExistsOfIngredients Vp Λ kb Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.existsPurelyTranscendentExtension ChartFractions.ChartCompatibility.LinkedChartGeometry.exists_linkedChartGeometry (ChartFractions.ChartCompatibility.exists_torsorAlgebra_chart p Vp Λ kb)
    (ChartFractions.ChartCompatibility.PointExtensionOnCharts.pointExtensionOnCharts Vp Λ kb) H.existsChartData H.hpr H.fry (tiltChartCoordinatesCompatible Vp Λ kb) (tiltChartDim Vp Λ kb)
    (DefiningEquationQuotient.zariskiChartRankAtCenterPoints Λ)
  have hWC : ExistsDictionaryInputWithBase Vp Λ kb := dictionaryInputWithBaseOfMonoRigidCover Vp Λ kb (existsDeltaAtBoundaryPoints p Λ kb) H.tilt (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.frameOfHomogeneousOpen Λ hB hFN)
    (openModelHasQuasiProjectiveSections_of_chartAxioms Λ (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN))
    (tiltProductDataExists_of_existsTiltWithProductStructure Vp Λ kb) H.nat
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.tiltCharts_linked_of_exists Vp Λ kb (tiltChartHomogeneous_of_cover Vp Λ kb (existsFiniteHomogeneousDoubleChartCover Vp Λ kb) productChart_exists (existsChartResidueMapOfResidueChar Vp Λ kb)) H.tauExt
      (chartExponentEqTiltExponentOfVanishing Vp Λ kb)) H.bb H.jLoc H.mci H.mct H.jId H.qc H.identityPrincipleOnDVRPoints (ChartFractions.ChartCompatibility.CenterOfChartLift.underTransport Vp Λ kb) H.rho hYF H.lab
    (ChartFractions.ChartCompatibility.UnderlyingPointExistence.existsUnder Vp Λ kb) (ChartFractions.ChartCompatibility.basisConditionOfLiesUnder Vp Λ kb) (ChartFractions.ChartCompatibility.linkedChartGeometryCondition Vp Λ kb) (ChartFractions.ChartCompatibility.sourceCompatibleOfComponentEquations Vp Λ kb)
    (ChartFractions.ChartCompatibility.ComponentEquations.targetCompatibleOfComponentEquations_of_existsLiftNear Vp Λ kb H.read) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.existsOverlapLocalization p)
    (ChartFractions.ChartCompatibility.CompatibleRingHom.compatibleCompRingHom p) exists_mvPowerSeries_ringHom_localization (existsTranslatedCoordinateAtlas_of_tiltChartCoordinatesCompatible Vp Λ kb (tiltChartCoordinatesCompatible Vp Λ kb)) (chartExponentEqTiltExponentOfVanishing Vp Λ kb)
    (ChartFractions.DictionaryWithoutBase.liesOver_iff_hasCompatibleReduction Vp Λ kb)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.existsPointOverOnChart_perfectCompleteValuation Vp Λ kb) (ChartFractions.PointsOverCharts.UntiltPointCenter.untiltPointCenter Vp Λ kb) (ChartFractions.PointsOverCharts.existsIntegralChart Vp kb) H.pt H.om
  exact existsTiltFrameWithMonomialPullbackOverBase_of Vp Λ kb hWC (MoveBallCorrespondence.existsDictRelOfLocalRing Vp Λ kb H.read) (invertibleMonomialPullbackIsMonomial Vp Λ kb) (existsDeltaAtBoundaryPoints p Λ kb) H.gradedStrictChart
    red t F₀ X' V Tv r₀ N hred

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
