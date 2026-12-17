import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogChartsAndTaylorMaps
import Desingularization.SemistableReduction.PolydiscInvariance.PositiveCharacteristicCharts
import Desingularization.SemistableReduction.PolydiscInvariance.VariableTorusFamily
import Desingularization.SemistableReduction.PolydiscInvariance.ToricRefinementGrowthBounds
import Desingularization.SemistableReduction.PolydiscInvariance.DirectionOfNonInvariantBall
import Desingularization.SemistableReduction.PolydiscInvariance.VisibilityDescent
import Desingularization.SemistableReduction.PolydiscInvariance.CoeffPreservationAfterScaling
import Desingularization.SemistableReduction.PolydiscInvariance.ScaledDeformationCoeffs
import Desingularization.SemistableReduction.PolydiscInvariance.LocalizationAwayNormal
import Desingularization.SemistableReduction.PolydiscInvariance.VariablesThroughRatFunc
import Desingularization.SemistableReduction.PolydiscInvariance.TranscendenceDegreeAppendVariable
import Desingularization.SemistableReduction.PolydiscInvariance.CoordinateLineExtension
import Desingularization.SemistableReduction.PolydiscInvariance.CenterExistence
import Desingularization.SemistableReduction.CubeCharts.InvariantBallDirection
import Desingularization.SemistableReduction.CubeCharts.CubeOfNonInvariantUnderUnitBall
import Desingularization.SemistableReduction.CubeCharts.LocalRadiusModelOfCubes
namespace Desingularization.SemistableReduction.CubeTranslations.LocalInduction

open Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ)
  (hE : Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n)

include k p n hE

theorem inductionTheorem (hStableChartAdaptedToAxes : Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxesInAllAmbients.{u}) : Desingularization.SemistableReduction.CubeTranslations.VisibleCoordinateChartsOnGaussExtension k n :=
  Desingularization.SemistableReduction.CubeTranslations.visibleCoordinateChartsOnGaussExtension_of_charP k n p (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.existsHahnEmbedding k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.largeAndComplete k p n hE) hStableChartAdaptedToAxes hE
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.weightedBoundProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussExtensionProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.regularChartLogCoordCorrespondence k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.carriedDeformationsSeparablyAlgebraic k p n hE) (hVariableTorusIsFamily := (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.variableTorusIsFamily k p n hE))

theorem directionConclusionOfInvariantBall_of_existsStableChart (hStableChartAdaptedToAxes : Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxesInAllAmbients.{u}) : Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfInvariantBall k n :=
  Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfInvariantBall.directionConclusionOfInvariantBall_of_toricRefinement k n (Desingularization.SemistableReduction.CubeTranslations.LocalInduction.inductionTheorem k p n hE hStableChartAdaptedToAxes) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.toricRefinementExists k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.chartComesFromInvariantBlowup k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.preservesNormalizationLocalizations k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.ballGaussPointProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.regularChartLogCoordCorrespondence k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussExtensionProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.weightedBoundProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.coeffSpanProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.deformationExtensionProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.coeffPreservationProperties k p n hE)

theorem directionConclusionOfNotInvariantBall_of_existsStableChart (hStableChartAdaptedToAxes : Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxesInAllAmbients.{u}) : Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall k n :=
  Desingularization.SemistableReduction.CubeTranslations.directionConclusionOfNotInvariantBall_of_ballIsProductOfAxes k n (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.chartSpectrum_properties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussExtensionProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.deformationExtensionProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.weightedBoundProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.regularChartLogCoordCorrespondence k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.ballGaussPointProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.ballIsProductOfAxes k p n hE) (Desingularization.SemistableReduction.CubeTranslations.preservesCoeffsAfterScaling_of_coeffSpanProperties k (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.coeffSpanProperties k p n hE)) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.carriedDeformationsSeparablyAlgebraic k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.scaledBallCarried k p n hE) (Desingularization.SemistableReduction.CubeTranslations.LocalInduction.inductionTheorem k p n hE hStableChartAdaptedToAxes)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.toricRefinementExists k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.chartComesFromInvariantBlowup k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.preservesCoeffsDescendsToSpecialization k p n hE)
    (Desingularization.SemistableReduction.CubeTranslations.visibilityDescendsToSpecialization k (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.coeffSpanProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.chartSpectrum_properties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.translationBallCommutes k p n hE))
    (Desingularization.SemistableReduction.CubeTranslations.scaledDeformationPreservesCoeffs_of_coeffPreservationProperties k (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.coeffSpanProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.deformationExtensionProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.coeffPreservationProperties k p n hE)
      (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.chartSpectrum_properties k p n hE))
    (Desingularization.SemistableReduction.CubeTranslations.awayIsNoetherianNormal_of_chartSpectrum k (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.chartSpectrum_properties k p n hE)) (Desingularization.SemistableReduction.CubeTranslations.varsFactorThroughRatFunc k) (Desingularization.SemistableReduction.CubeTranslations.varsSnocTrdeg k)
    (Desingularization.SemistableReduction.CubeTranslations.coordinateLineExtends k)
    (Desingularization.SemistableReduction.CubeTranslations.existsCenter_of_valuationPoint k (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.valuationPoint_properties k p n hE))

theorem allLocalCases (hStableChartAdaptedToAxes : Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxesInAllAmbients.{u}) : Desingularization.SemistableReduction.Cubes.ExistsLocalRadiusModelUpToDim k n :=
  Desingularization.SemistableReduction.CubeTranslations.existsLocalRadiusModelUpToDim_of_cubeConclusions k n (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.cubeConclusionOfInvariantUnderUnitBall k p n hE)
    (Desingularization.SemistableReduction.CubeTranslations.cubeConclusionOfNotInvariantUnderUnitBall_of_cubeModel k n (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.cellDecompositionExists k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.stableIdealHomogeneousComponents k p n hE)
      (Desingularization.SemistableReduction.CubeTranslations.of_directionConclusionOfInvariantBall k n (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.localAlgebraInputs_of_logCharts k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.cubeFamily_properties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.familyResults k p n hE)
        (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.normCalculus k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.cubePointLiesOverUniquePoint k p n hE)
        (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussExtensionProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.regularChartLogCoordCorrespondence k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.centersOnCubesAndBlowups k p n hE)
        (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.stableIdealOfPreservedIdeal k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.preservedByTorusOfBasisTori k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.cubeGaussPoints k p n hE)
        (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.normalizeLocalRingTrans k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.varsMapAppend k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.isCube_of_comp k p n hE)
        (Desingularization.SemistableReduction.CubeTranslations.LocalInduction.directionConclusionOfInvariantBall_of_existsStableChart k p n hE hStableChartAdaptedToAxes) (Desingularization.SemistableReduction.CubeTranslations.LocalInduction.directionConclusionOfNotInvariantBall_of_existsStableChart k p n hE hStableChartAdaptedToAxes)
        (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.existsCubeTranslationData k p n hE))
      (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.existsGoodModelOnProductCube k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussExtensionProperties k p n hE))
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.localAlgebraInputs_of_logCharts k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.cubeFamily_properties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.familyResults k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.normCalculus k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.cubeGaussPoints k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.rhoCriteria k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussPointUnique k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussPointSeparation k p n hE)

end Desingularization.SemistableReduction.CubeTranslations.LocalInduction
