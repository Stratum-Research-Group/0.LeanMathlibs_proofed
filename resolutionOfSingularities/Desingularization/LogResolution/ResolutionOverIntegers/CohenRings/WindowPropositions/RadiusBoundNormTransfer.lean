import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.ChartDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.TorusTwistLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.InitialRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BaseIdealsOfTiltIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ChartAxiomsAndMatchedTiltIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.DescendedIdealNormPow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.LiftedIdealNormUniformizerBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltPairCorrespondenceTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PartnersInClosedBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.HomogeneousTiltIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.NormalizedBlowupPropertiesOverWittBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SncPrincipalViaNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ConstancyOnDiscTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PrincipalityAtCorrespondingCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumUnderTorusTwist
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.PolydiscIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.AdaptedProductCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ClosedBallOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.TubePointSetup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ClosedRadiusBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartMonomialFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalTiltExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatPAdicLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisOfRegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisSpreadsOut
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltIdealCorrespondence

structure RadiusBoundAndNormTransfer (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] : Prop where
  upH2 : LiftedIdealNormBounds.ExistsRadiusElementBoundingPowers p Λ kb
  tr : NormalizedBlowupCenters.TransferEveryBase p Λ kb
  unitBallTransferEveryBase : NormalizedBlowupCenters.UnitBallTransferEveryBase p Λ kb
  trN : PrincipalityTransfer.TransferNormAtEveryBase p Λ kb

structure LiftedNormChartSupremumHypotheses : Prop where
  up : ∀ (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb],
    LiftedIdealNormBounds.LiftedIdealNormConstOnClosedBalls p Λ kb
  supremumOnChart : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ),
    SupremumOnChart Λ p κ red s t φ
  hom : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ], HomogeneousChartData.ExistsHomogeneousChartData Λ
  radiusBoundAndNormTransfer_of_hasDatum : ∀ (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb],
    HasReductionDatum p Λ kb → RadiusBoundAndNormTransfer p Λ kb

theorem LiftedNormChartSupremumHypotheses.flatPAdicLiftExists (_H : LiftedNormChartSupremumHypotheses.{u}) : ∀ (p : ℕ) [Fact p.Prime], FlatPAdicLiftExists.{u} p := fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatPAdicLiftExists p

theorem LiftedNormChartSupremumHypotheses.existsStrictChartWithDimension (H : LiftedNormChartSupremumHypotheses.{u}) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ :=
  ChartDistance.ChartDistanceBallPoints.existsStrictChartWithDimension_of_localTiltExists H.flatPAdicLiftExists (LocalTiltPresentation.localTiltExists Λ) (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.pBasisOfRegularLocalRing p) fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.pBasisSpreadsOut p

theorem LiftedNormChartSupremumHypotheses.existsDescendedIdealNormPow (H : LiftedNormChartSupremumHypotheses.{u}) (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb]
    [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : LiftedIdealNormBounds.ExistsDescendedIdealNormPow p Λ kb :=
  LiftedIdealNormBounds.existsDescendedIdealNormPow_of_liftedIdealNormBounds p Λ kb (LiftedIdealNormBounds.liftedIdealNormBoundedByUniformizerPow p Λ kb) (H.up p Λ kb) (LiftedIdealNormBounds.partnersInClosedBall p Λ kb)
    (LiftedIdealNormBounds.tiltPairCorrespondenceTube p Λ kb) (ChartFractions.PointSupport.HomogeneousComponentNorm.IntegralClosureIdealNorm.exists_homogeneous_tilt_ideal_with_same_norm p Λ kb)

theorem LiftedNormChartSupremumHypotheses.chartExtensionTiltNormHypotheses (H : LiftedNormChartSupremumHypotheses.{u}) : ChartExtensionTiltNormHypotheses.{u} where
  ext := chartExtension
  hExistsTiltIdealNormEqPow := TiltSupremumLiftsOfMoveRefinement.existsTiltIdealNormEqPow_of_descendedIdealNormPow H.existsDescendedIdealNormPow
  dat Λ _ _ p _ κ _ _ red e m s t φ hB :=
    ⟨H.existsStrictChartWithDimension Λ, PolydiscEvaluation.PolydiscDataExistence.exists_lift_near_of_mem_ball_of_separated Λ, PrimeCoordinateClosedBall.coordIsUnitOrPrime Λ,
      fun hB _ _ _ _ _ _ _ _ _ _ F eqv _ => OrderReductionOnBalls.closedRadiusBallSubsetUnitBall_of_frobeniusLiftBase hB
        (OrderReductionOnBalls.monomialEqProdChartCoordMulUnit Λ p κ red s t φ (ChartDistance.ChartDistanceBallPoints.logCoordIsUnitOrPrime Λ)) F eqv,
      SupremumOnClosedBall.supremumIsPowerOfHomogeneousIdealNorm_of_torusTwist Λ p κ red s t φ (H.supremumOnChart Λ p κ red s t φ)
        (TorusTwistLocalization.supremumInvariantUnderTorusTwist_of_finiteNormalization Λ p κ red s t φ (ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB)
          (ChartDistance.ChartDistanceBallPoints.existsGradedStrictChartWithDimension_of_homogeneousData H.flatPAdicLiftExists (H.hom Λ)) (fun Vp n S _ => torusTwistLiftOfGradedChart Vp n S) (PolydiscEvaluation.PolydiscDataExistence.exists_lift_near_of_mem_ball_of_separated Λ) chartExtension)
        (ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB)⟩
  ascentDescentComparisons_of_hasReductionDatum p _ Λ kb _ _ _ _ _ h := by
    have B := H.radiusBoundAndNormTransfer_of_hasDatum p Λ kb h
    obtain ⟨red, m, t, e, s, φ, hB⟩ := id h
    have hFN := ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p kb Λ red e m s t φ hB
    have hN := FrobeniusLiftBase.normalizedBlowupProperties_of_frobeniusLiftBase (FiniteNormalization.normalizationFinite_of_finiteNormalization Λ hFN) hB
    exact ⟨existsMatchedTiltIdealOfStable_of_polynomialBound p Λ kb (H.existsDescendedIdealNormPow p Λ kb) B.upH2
        (fun _ _ _ _ Vp _ _ _ _ _ _ hB => JacobianPolydiscComparison.isConstantOnPolydiscsOfCompletedRadius Vp Λ kb hB), sncPrincipalIffLiftSncPrincipal_of_normalizedBlowup p Λ kb hN, constOnDiscIffLiftConstOnDisc_of_normalizedBlowup p Λ kb hN,
      NormalizedBlowupCenters.liftSncPrincipalIffTiltSncPrincipal_of_hasWittBaseOver p Λ kb B.tr (PrincipalityTransfer.principalIffAtCorrespondingCentersEveryBase_of_transferNorm p Λ kb B.trN
        (fun _ _ _ _ Vp _ _ _ _ _ _ hB => TiltCorrespondence.TiltCorrespondence.tubeCorrespondence Vp Λ kb hB) hFN) hFN h, NormalizedBlowupCenters.liftConstOnDiscIffTiltNormConst_of_hasWittBaseOver p Λ kb B.unitBallTransferEveryBase B.tr hFN
        (NormalizedBlowupCenters.existsCentersInNormalizedBlowups p Λ kb) (NormalizedBlowupCenters.sncPrincipalIffAtCentersOfLift_of_normalizedBlowup p Λ kb hN) h,
      fun O _ _ _ Vp => existsTiltContraction_of_existsStrictChart H.existsStrictChartWithDimension p O Vp Λ kb, ExistsDescentOfBallConstTiltIdeal.existsBaseIdealOfTiltIdeal p Λ kb⟩
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
