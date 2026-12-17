import Desingularization.SemistableReduction.CubeCharts.LocalCasesInduction
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.InvariantBallDirection
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.LocalRadiusModelOfCubes
import Desingularization.FunctorialResolution.BlockChains.PositiveCharacteristicResolution.LogChartsAndTaylorMaps
namespace Desingularization.SemistableReduction.CubeTranslations.LocalInduction

open Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ)
  (hE : Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n)

include k p n hE

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.LocalInduction.allLocalCases (hStableChartAdaptedToAxes : Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxesInAllAmbients.{u}) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalRadiusModelUpToDim k n :=
  _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.existsLocalRadiusModelUpToDim_of_cubeConclusions k n (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.cubeConclusionOfInvariantUnderUnitBall k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.cubeConclusionOfNotInvariantUnderUnitBall_of_cubeModel k n (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.cellDecompositionExists k p n hE) (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.stableIdealHomogeneousComponents k p n hE)
      (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.of_directionConclusionOfInvariantBall k n (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.localAlgebraInputs_of_logCharts k p n hE) (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.cubeFamily_properties k p n hE) (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.familyResults k p n hE)
        (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.normCalculus k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.cubePointLiesOverUniquePoint k p n hE)
        (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussExtensionProperties k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.regularChartLogCoordCorrespondence k p n hE) (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.centersOnCubesAndBlowups k p n hE)
        (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.stableIdealOfPreservedIdeal k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.preservedByTorusOfBasisTori k p n hE) (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.cubeGaussPoints k p n hE)
        (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.normalizeLocalRingTrans k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.varsMapAppend k p n hE) (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.isCube_of_comp k p n hE)
        (Desingularization.SemistableReduction.CubeTranslations.LocalInduction.directionConclusionOfInvariantBall_of_existsStableChart k p n hE hStableChartAdaptedToAxes) (Desingularization.SemistableReduction.CubeTranslations.LocalInduction.directionConclusionOfNotInvariantBall_of_existsStableChart k p n hE hStableChartAdaptedToAxes)
        (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.existsCubeTranslationData k p n hE))
      (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.existsGoodModelOnProductCube k p n hE) (Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.gaussExtensionProperties k p n hE))
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.localAlgebraInputs_of_logCharts k p n hE) (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.cubeFamily_properties k p n hE) (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.familyResults k p n hE) (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.normCalculus k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.cubeGaussPoints k p n hE) (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.rhoCriteria k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.gaussPointUnique k p n hE) (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogChartPropositions.gaussPointSeparation k p n hE)

end Desingularization.SemistableReduction.CubeTranslations.LocalInduction
