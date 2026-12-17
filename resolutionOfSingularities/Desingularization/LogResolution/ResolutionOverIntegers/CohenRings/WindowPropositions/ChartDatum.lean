import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.StrictChartWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.TorusFrameSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.SncBallReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.StrictNormalCrossingsProduct
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltLiftsOfGaussPointNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.StableNormConstantAlongMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumConditionsOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltPointsOverBoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CoherentLiftIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.IdealNormConstancy
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.NormalizedBlowupProjection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltIdealCorrespondence

structure ChartDatumInputs (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : Prop where
  existsStrictChart : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ
  read : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ
  prime : CoordIsUnitOrPrime Λ
  closedBallSubsetOfWindow : ClosedBallSubsetOfWindowPremises Λ p κ red s t φ
  hSupPowHomogeneousIdealNorm : HasSupremumPowOfHomogeneousIdealNorm Λ p κ red s t φ

structure AscentDescentComparisons (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] : Prop where
  hMatchedTiltIdealOfStable : ExistsMatchedTiltIdealOfStable p Λ kb
  hSncPrincipalIffLift : SncPrincipalIffLiftSncPrincipal p Λ kb
  qc : ConstOnDiscIffLiftConstOnDisc p Λ kb
  hatSnc : LiftSncPrincipalIffTiltSncPrincipal p Λ kb
  hatBall : LiftConstOnDiscIffTiltNormConst p Λ kb
  hExistsTiltIdealOfStable : ExistsTiltIdealOfStable p Λ kb
  hExistsBaseIdealOfTilt : ExistsBaseIdealOfTiltIdeal p Λ kb

structure ChartExtensionTiltNormHypotheses : Prop where
  ext : ChartPointExtendsAlongChartMap.{u}
  hExistsTiltIdealNormEqPow : TiltSupremumLiftsOfMoveRefinement.ExistsTiltIdealNormEqPowOfBallConstant.{u}
  dat : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ →
    ChartDatumInputs Λ p κ red s t φ
  ascentDescentComparisons_of_hasReductionDatum : ∀ (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb],
    HasReductionDatum p Λ kb → AscentDescentComparisons p Λ kb

namespace ChartExtensionTiltNormHypotheses

variable (H : ChartExtensionTiltNormHypotheses.{u})
include H

theorem windowForAllBases : WindowForAllBases.{u} := fun Λ _ _ p _ κ _ _ red e m s t φ hB =>
  SupremumOnClosedBall.supremumEqIdealNormOfMoveClosedSet_of_closedBallSubset Λ p κ red s t φ (ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB) (H.dat Λ p κ red s t φ hB).existsStrictChart H.ext
    (H.dat Λ p κ red s t φ hB).closedBallSubsetOfWindow hB

theorem supBallForAllBases : SupBallForAllBases.{u} := fun Λ _ _ p _ κ _ _ red e m s t φ hB =>
  SupremumOnClosedBall.supremumConstantOnClosedBall_of_finiteNormalization Λ p κ red s t φ (ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB) (H.dat Λ p κ red s t φ hB).read
    (H.dat Λ p κ red s t φ hB).prime hB

theorem supIdealForAllBases : SupIdealForAllBases.{u} := fun Λ _ _ p _ κ _ _ red _ _ s t φ hB => (H.dat Λ p κ red s t φ hB).hSupPowHomogeneousIdealNorm hB

theorem sncBallComparisons (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
    (h : HasReductionDatum p Λ kb) : SncBallComparisons p Λ kb := by
  have B := H.ascentDescentComparisons_of_hasReductionDatum p Λ kb h
  obtain ⟨red, m, t, e, s, φ, hB⟩ := h
  have hFN := ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p kb Λ red e m s t φ hB
  exact SncBallComparisonsAtBase.toSncBallComparisons ⟨B.hMatchedTiltIdealOfStable, liftIdealIsCoherent_of_chartAxioms p Λ kb (FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hB) (FrobeniusLiftBase.varietyProperties_of_frobeniusLiftBase hB) (FrobeniusLiftBase.idealSheafProperties_of_frobeniusLiftBase hB), B.hSncPrincipalIffLift, B.qc,
    B.hatSnc, B.hatBall, fun O _ _ _ Vp => AscendingCharts.BlowupProjection.ProductChartBlowup.productPullbackNormAndSncPrincipal p O Vp Λ kb, fun O _ _ _ Vp => UnitBallGaussNorm.seesIffIdealNormConstant p O Vp Λ kb,
    existsTiltPointOverBoundaryTube p Λ kb, FrobeniusLiftBase.valuativePointProperties_of_frobeniusLiftBase hB, FrobeniusLiftBase.normalizedBlowupProperties_of_frobeniusLiftBase (FiniteNormalization.normalizationFinite_of_finiteNormalization Λ hFN) hB, FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hB,
    FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hB hFN, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.openSubsetIsVariety Λ hB⟩

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem torusFrameSupremumInputs (hB : FrobeniusLiftBase Λ p κ red s t φ) (exT : letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p
      ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), ExistsTiltFrameWithMonomialPullbackTrivialMoves Vp Λ κ) :
    TorusFrameSupremumInputs Λ p κ red s t φ :=
  have hFN := ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  have L := tiltLifts_of_windowForAllBases H.supIdealForAllBases H.supBallForAllBases H.windowForAllBases H.hExistsTiltIdealNormEqPow
  ⟨exT, tiltFrameGradedPointsLocal, L.1, L.2.1,
    tiltStableIdealDescends_of_descentComparisons fun p _ Λ kb _ _ _ _ _ h => descentComparisons_of_existsTiltIdealOfStable (H.ascentDescentComparisons_of_hasReductionDatum p Λ kb h).hExistsTiltIdealOfStable (H.ascentDescentComparisons_of_hasReductionDatum p Λ kb h).hExistsBaseIdealOfTilt stableNormConstAlongMoves,
    L.2.2, tiltGaussPointNormLe, tiltSncPrincipalIff_of_sncBallComparisons H.sncBallComparisons, tiltConstOnBallIffDominated_of_sncBallComparisons H.sncBallComparisons, H.windowForAllBases Λ p κ red s t φ,
    SupremumOnClosedBall.untiltIdealNormLeSupremum_of_finiteNormalization Λ p κ red s t φ hFN (H.dat Λ p κ red s t φ hB).existsStrictChart H.ext, SupremumOnClosedBall.blowupPointIsCenterOfUntiltPoint_of_finiteNormalization Λ p κ red s t φ hFN,
    SupremumOnClosedBall.blowupOffBoundaryIsSncPrincipal Λ, H.supBallForAllBases Λ p κ red s t φ, H.supIdealForAllBases Λ p κ red s t φ⟩

theorem torusWindowProposition (exT : letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p
      ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), ExistsTiltFrameWithMonomialPullbackTrivialMoves Vp Λ κ) :
    ResolutionHypothesesOfCharP p κ → TorusWindowPropositionWithoutLevelIdeals Λ p κ red s t φ := fun hR hB =>
  have hFN := ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  torusWindowProposition_of_existsStrictChart Λ p κ red s t φ hFN (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN) (H.dat Λ p κ red s t φ hB).read
    (H.dat Λ p κ red s t φ hB).existsStrictChart H.ext (windowDataExistsOfTorusFrame_of_supremumInputs Λ p κ red s t φ (H.torusFrameSupremumInputs Λ p κ red s t φ hB exT)) hR hB

theorem windowProposition (exT : letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p
      ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), ExistsTiltFrameWithMonomialPullbackTrivialMoves Vp Λ κ)
    (exW : letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p
      ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), ExistsTiltFrameWithMonomialPullbackOverBase Vp Λ κ)
    (hMv : SupTConstAlongOpenMovesOfLevel Λ p κ red s t φ) : ResolutionHypothesesOfCharP p κ → WindowPropositionWithoutLevelIdeals Λ p κ red s t φ := fun hR hB =>
  have hFN := ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  windowProposition_of_existsStrictChart Λ p κ red s t φ hFN (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN) (H.dat Λ p κ red s t φ hB).read
    (H.dat Λ p κ red s t φ hB).existsStrictChart H.ext
    (windowDataExistsOfFrameOverBaseChain_of_supremumInputs Λ p κ red s t φ ⟨H.torusFrameSupremumInputs Λ p κ red s t φ hB exT, exW, hMv⟩)
    (windowDataExistsOfTorusFrame_of_supremumInputs Λ p κ red s t φ (H.torusFrameSupremumInputs Λ p κ red s t φ hB exT)) hR hB

end ChartExtensionTiltNormHypotheses

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
