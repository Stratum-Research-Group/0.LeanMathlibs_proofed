import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.CubeCharts.LocalCasesInduction
import Desingularization.SemistableReduction.SncBlowups.StableModelConditions
import Desingularization.SemistableReduction.SncBlowups.MultiGaussExtensionStableChart
import Desingularization.SemistableReduction.SncBlowups.TorusPresentationCompatibility
import Desingularization.SemistableReduction.SncBlowups.MultiGaussExtensionRegularity
import Desingularization.SemistableReduction.SncBlowups.GaussExtensionLiftOfRadius
import Desingularization.SemistableReduction.SncBlowups.ChartPreparation
import Desingularization.SemistableReduction.SncBlowups.GaussExtensionLift
import Desingularization.SemistableReduction.SncBlowups.RegularDescent
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModel
import Mathlib
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
import Desingularization.SemistableReduction.FunctionFieldModels.StalkRegularIntegrallyClosed
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedVarietySpace
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatedness
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParameters
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenter
import Desingularization.SemistableReduction.FunctionFieldModels.CenterOfTrivialGrading
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRing
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChart
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.SemistableReduction.LogChartAlgebra.DimensionFormula
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecialization
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphism
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModel
import Desingularization.SemistableReduction.FunctionFieldModels.IsoOfAffineOpens
import Desingularization.SemistableReduction.PolydiscInvariance.SeparatingInvariantCoordinates
import Desingularization.SemistableReduction.PolydiscInvariance.SmallFiberBallInvariance
import Desingularization.SemistableReduction.PolydiscInvariance.CarriedScaledBalls
import Desingularization.SemistableReduction.PolydiscInvariance.WeightedBoundProperties
import Desingularization.SemistableReduction.PolydiscInvariance.ChartExistence
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ProjectiveResolution
open Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions
universe u
section
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ) (hE : Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n)
include k p n hE
theorem existsStableChartAtMultiGaussExtension (hExistsStableChartAdapted : Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxesInAllAmbients.{u}) : Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableChartAtMultiGaussExtension k n :=
  Desingularization.SemistableReduction.SingularLocusIdeals.existsStableChartAtMultiGaussExtension n
    (Desingularization.SemistableReduction.SingularLocusIdeals.preparationInDim n (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.chartSpectrum_properties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.valuationPoint_properties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.coeffSpanProperties k p n hE)
      (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.weightedBoundProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.carriedDeformationsSeparablyAlgebraic k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.regularChartLogCoordCorrespondence k p n hE)
      (Desingularization.SemistableReduction.CubeTranslations.existsSeparatingInvariantCoordinates_of_coeffSpanProperties (k := k) p (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.coeffSpanProperties k p n hE))
      (Desingularization.SemistableReduction.CubeTranslations.smallFiberBallsInvariant_of_weightedBoundProperties (k := k) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.weightedBoundProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.deformationExtensionProperties k p n hE))
      (Desingularization.SemistableReduction.CubeTranslations.ballsAndStandardEtaleFormsExist k)
      (Desingularization.SemistableReduction.CubeTranslations.familiesPreservePushedValuation_of_weightedBoundProperties k (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.weightedBoundProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.coeffSpanProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.deformationExtensionProperties k p n hE))
      (Desingularization.SemistableReduction.CubeTranslations.chartsSeeingFunctionsExist (k := k) n (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.existsHahnEmbedding k p n hE) hE (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.weightedBoundProperties k p n hE)
        (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussExtensionProperties k p n hE)))
    (Desingularization.SemistableReduction.SingularLocusIdeals.existsGaussExtensionLiftOfRadiusPow (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.chartSpectrum_properties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.scaledBallCarried k p n hE)
      (Desingularization.SemistableReduction.CubeTranslations.pushedGaussPointExists_of_weightedBoundProperties k (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.weightedBoundProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.coeffSpanProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.deformationExtensionProperties k p n hE)
        (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.chartSpectrum_properties k p n hE))
      (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussExtensionProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.regularChartLogCoordCorrespondence k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.ballGaussPointProperties k p n hE)
      (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.weightedBoundProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.deformationExtensionProperties k p n hE))
    (Desingularization.SemistableReduction.SingularLocusIdeals.existsRegularAtMultiGaussExtension n (Desingularization.SemistableReduction.CubeTranslations.LocalInduction.inductionTheorem k p n hE hExistsStableChartAdapted) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.toricRefinementExists k p n hE)
      (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussExtensionProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.carriedDeformationsSeparablyAlgebraic k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.deformationExtensionProperties k p n hE)
      (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.chartSpectrum_properties k p n hE))
    (Desingularization.SemistableReduction.SingularLocusIdeals.existsLiftToGaussExtension (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.chartSpectrum_properties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussExtensionProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.coeffPreservationProperties k p n hE)
      (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussNormProperties k p n hE))
    (Desingularization.SemistableReduction.SingularLocusIdeals.existsRegularDescendingFromPushed_of_chartComesFromInvariantBlowup (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.chartSpectrum_properties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.regularChartLogCoordCorrespondence k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.preservesCoeffsDescendsToSpecialization k p n hE)
      (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.chartComesFromInvariantBlowup k p n hE))
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.regularChartLogCoordCorrespondence k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussExtensionProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.sncLogCoordProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.chartSpectrum_properties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.coeffPreservationProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussNormProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.coeffSpanProperties k p n hE)
theorem hasLocalDominatingModelsUpToDim (hExistsStableChartAdapted : Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxesInAllAmbients.{u}) : Desingularization.SemistableReduction.Cubes.HasLocalDominatingModelsUpToDim k n :=
  Desingularization.SemistableReduction.SingularLocusIdeals.StableModels.hasLocalDominatingModelsUpToDim n (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.carriedDeformationsSeparablyAlgebraic k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.normCalculus k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.familyChain_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.chainLiftsToBlowupOpen k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.centersOnCubesAndBlowups k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.extendStrictlyStableIdeal k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.hypotheses_hold k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.cubeFamily_properties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussExtensionProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.weightedBoundProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussPoint_properties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.cubeGaussPoints k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.existsLogChartNearPoint k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.goodLocusInvariant k p n hE) (Desingularization.SemistableReduction.SingularLocusIdeals.ProjectiveResolution.existsStableChartAtMultiGaussExtension k p n hE hExistsStableChartAdapted)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.coeffPreservationProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussPointUnique k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussPointSeparation k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.localAlgebraInputs_of_logCharts k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.chartComesFromInvariantBlowup k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.existsLocalization k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.localizationProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.monomialDivisorUnitTimesMonomial k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.existsPatchOnSliceForAllFrames k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.regularChartLogCoordCorrespondence k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.codimLEOfRestriction k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.exists_restriction_to_closure k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.rhoCriteria k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.stability_properties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.stableIdealClosureProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.existsCubeSystem k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.hasTorusPresentations k p n hE)
    (Desingularization.SemistableReduction.SingularLocusIdeals.torusCompatible_of_hasTorusPresentations (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.hasTorusPresentations k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.coeffSpanProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.deformationExtensionProperties k p n hE))
    (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.torusSplitsAlongWeightBasis k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.toricResolution k p n hE)
end
end Desingularization.SemistableReduction.SingularLocusIdeals.ProjectiveResolution
