import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.LiftedNormChartSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.MatchedTiltIdealOfStable
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.MixedLaurentGradedZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.TiltCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousLocalTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.GradedStrictChartOfLocalTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricResolutionOfFlatSpread
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatSpreadOfLogRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ClosingPropertiesOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.LiftedIdealNormOnBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TiltChartHypotheses
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

structure SupremumOnChartForAll : Prop where
  dat : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ), SupremumOnChart Λ p κ red s t φ

namespace SupremumOnChartForAll

variable (H : SupremumOnChartForAll.{u})

theorem existsHomogeneousChartData (_H : SupremumOnChartForAll.{u}) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : HomogeneousChartData.ExistsHomogeneousChartData Λ :=
  HomogeneousChartData.HomogeneousChartData.existsHomogeneousChartData_of_homogeneousLocalTiltExists (fun p _ κ _ _ red e m s t φ hB => LogRegularToricCharts.LogResolutionFromFiniteNormalization.sncLocusOpen_of_normalizationFinite
    (FiniteNormalization.normalizationFinite_of_finiteNormalization Λ (ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB)) hB
    (LogRegularToricCharts.ToricResolutionFromFlatSpread.existsBasicOpenIsSncAt_of_flatSpread hB (LogRegularToricCharts.LogCoordinateNeighborhood.logRegularFlatSpread Λ))) (HomogeneousLocalTilt.homogeneousLocalTiltExists Λ)

include H

theorem liftedNormChartSupremumHypotheses : LiftedNormChartSupremumHypotheses.{u} where
  up p _ Λ kb _ _ _ _ _ := ChartFractions.PointSupport.PulledCoordinates.liftedIdealNormConstOnClosedBalls p Λ kb
  supremumOnChart := H.dat
  hom := H.existsHomogeneousChartData
  radiusBoundAndNormTransfer_of_hasDatum p _ Λ kb _ _ _ _ _ _ :=
    { upH2 := LiftedIdealNormBounds.existsRadiusElementBoundingPowers p Λ kb (ChartFractions.PointSupport.PulledCoordinates.extendedPowersBoundedOfRadiusElement p Λ kb)
      tr := fun _ _ _ _ Vp _ _ _ _ _ _ hB =>
        TiltCorrespondence.TiltCorrespondence.transferOnTubes_of_transferInCharts Vp Λ kb hB (DoubleChartCorrespondence.sncIffTiltSncOnChartOfBoundedSeminorms Vp hB)
      unitBallTransferEveryBase := fun _ _ _ _ Vp _ _ _ _ _ _ hB =>
        TiltCorrespondence.TiltCorrespondence.idealNormsOnUnitBallEqTilt_of_unitBallCorrespondenceInTiltPair Vp Λ kb hB (DoubleChartCorrespondence.unitBallCorrespondenceInTiltPair Vp hB)
      trN := fun _ _ _ _ Vp _ _ _ _ _ _ hB =>
        TiltCorrespondence.TiltCorrespondence.transferNormOnTubes_of_transferNormInCharts Vp Λ kb hB (DoubleChartCorrespondence.existsSncCoordsSameNormsOnChart Vp hB) }

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

omit [Desingularization.LogResolution.FrobeniusFinite κ] in
theorem existsTiltWithProductStructureOfAlgClosed : ExistsTiltWithProductStructureOfAlgClosed Λ p κ := fun _ _ _ _ Vp _ _ _ _ _ _ hB hAC =>
  TiltCorrespondence.TiltedDoubleChart.existsTiltWithProductStructure_of_tiltChartHypotheses Vp Λ hB hAC
    ⟨ChartDistance.ChartDistanceBallPoints.existsGradedStrictChartOfNatCastNeZero_of_homogeneousData H.liftedNormChartSupremumHypotheses.flatPAdicLiftExists (H.existsHomogeneousChartData Λ), gradedZariskiChartOverMixedLaurentExtension Λ⟩

theorem torusWindowProposition : ResolutionHypothesesOfCharP p κ → TorusWindowPropositionWithoutLevelIdeals Λ p κ red s t φ :=
  torusWindowProposition_of_liftedNormChartSupremum Λ p κ red s t φ H.liftedNormChartSupremumHypotheses (H.existsTiltWithProductStructureOfAlgClosed Λ p κ)

end SupremumOnChartForAll

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
