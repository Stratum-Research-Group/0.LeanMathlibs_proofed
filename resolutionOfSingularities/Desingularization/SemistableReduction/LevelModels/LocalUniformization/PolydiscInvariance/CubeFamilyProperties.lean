import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedBoundProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BoundedOnBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SemistableChartLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BallProductOfAxes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SeparableAlgebraicity
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.VariableTorusFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TorusSplitting
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RatFuncLiftFirstVariable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.VariablesSnoc
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.AdjoinVariablesCoordinateLine
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CenterOfValuation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.StableIdealHomogeneousComponents
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointIsGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointsOfCubes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CentersOnCubesAndBlowups
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.NormContinuity
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem gaussCube_of_cubeFamilyProperties (hL : CubeTowers.AlgebraicLemmas vk) (hFL : CubeTowers.CubeFamilyProperties vk) (hFC : CubeTowers.FamilyLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (hQ : BallFamilies.CubePointLiesOverUniquePoint vk)
    (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk) (hW : BallFamilies.CubeWordsExtend vk) (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined vk) (hCubeChartsOverPrincipalChart : BallFamilies.CubeChartsOverPrincipalChart vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (hGE : GaussExtensionProperties vk) :
    GaussPointsOfCubes vk := by
  have hStableHomogeneousComponents := StableIdealHomogeneousComponents.stableIdealHomogeneousComponents_of_properties (vk := vk) hL hFL hFC hC hGE hCubeGradingDetermined hCubeChartsOverPrincipalChart
  have hC1 := gaussPointIsGaussExtension_of_gaussExtensionProperties (vk := vk) hL hFC hWeightedBoundProperties hGE hW hQ hExistsUniqueGaussPoint
  exact gaussPointsOfCubes_of_gaussPointIsGaussExtension (vk := vk) hL hFL hFC hC hWeightedBoundProperties hGE hW hStableHomogeneousComponents hC1

theorem weightedBound_and_gaussExtension_of_cubeFamilyProperties (hBase : CommutativeAlgebra.SpecLocalizationProperties vk) (hA : BallFamilies.CoeffSpanProperties vk) (hB : BallFamilies.PowerSeriesExtensionProperties vk) (hQ : BallFamilies.CubePointLiesOverUniquePoint vk) (hE : BallFamilies.ExtensionMapsFieldOfDefinitionToPowerSeries vk)
    (hL : CubeTowers.AlgebraicLemmas vk) (hFL : CubeTowers.CubeFamilyProperties vk) (hFC : CubeTowers.FamilyLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk)
    (hDP : CommutativeAlgebra.LogCharts.DimensionFormulaPoint vk) (hMonomialEqUnitMulTerm : CommutativeAlgebra.LogCharts.MonomialEqUnitMulTerm vk) (hTP : CommutativeAlgebra.LogCharts.TaylorMapExistsUnique vk) (hLogCoordSepTrBasis : CommutativeAlgebra.LogCharts.LogCoordIsSeparatingTranscendenceBasis vk) (hGC : CommutativeAlgebra.LogCharts.LogChartNearGoodPoint vk)
    (hPt : CommutativeAlgebra.ValuationPointProperties vk) (hW : BallFamilies.CubeWordsExtend vk) (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined vk) (hCubeChartsOverPrincipalChart : BallFamilies.CubeChartsOverPrincipalChart vk) (hCubeBlowupLiesOverBlowup : BallFamilies.CubeBlowupLiesOverBlowup vk)
    (hES : EtaleSeriesHaveCoeffsInFieldOfDefinition vk) (hML : NormBoundOfNonunitsAtLocalization vk) (hYP : CommutativeAlgebra.LogCharts.FreeParameterPrime vk) :
    WeightedBoundProperties vk ∧ BoundedOnBlowupAndDivisors vk ∧ GaussExtensionProperties vk ∧ SemistableChartLogCoordinates vk ∧ BallIsProductOfAxes vk ∧ SeparableAlgebraicityOfWords vk ∧ VariableTorusIsFamily vk ∧ TorusMapsCoeffsIntoOfBasisTori vk ∧ ExistsRatFuncLiftOfFirstVar (k := k) ∧ VarsSnocOfIntermediateField (k := k) ∧
      AdjoinVariablesPreservesCoordinateLine vk ∧ ExistsCenterOfValuation vk ∧ GaussPointsOfCubes vk ∧ CenterMemSpecNormalizationOnCubeAndBlowup vk ∧ CubeUniqueUpToRelabelling vk ∧ NormsContinuousAlongGaussPoints vk := by
  have hWeightedBoundProperties : WeightedBoundProperties vk := weightedBoundProperties (vk := vk)
  have hGE : GaussExtensionProperties vk := gaussExtensionProperties_of_coeffSpanProperties (vk := vk) hWeightedBoundProperties hA hB hE
  have hGCu : GaussPointsOfCubes vk := gaussCube_of_cubeFamilyProperties vk hL hFL hFC hC hQ hExistsUniqueGaussPoint hW hCubeGradingDetermined hCubeChartsOverPrincipalChart hWeightedBoundProperties hGE
  refine ⟨hWeightedBoundProperties, boundedOnBlowupAndDivisors_of_weightedBoundProperties (vk := vk) hWeightedBoundProperties, hGE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hGCu, ?_, ?_, ?_⟩
  · exact semistableChartLogCoordinates k (vk := vk) hA hBase hDP hMonomialEqUnitMulTerm hTP hLogCoordSepTrBasis hGC hYP
  · exact ballIsProductOfAxes_of_weightedBoundProperties k (vk := vk) hWeightedBoundProperties hA hB
  · exact separableAlgebraicityOfWords (vk := vk) hBase hES
  · exact variableTorusIsFamily_of_gaussExtensionProperties k (vk := vk) hGE hML
  · exact torusMapsCoeffsIntoOfBasisTori_of_coeffSpanProperties (vk := vk) hA hB
  · exact existsRatFuncLiftOfFirstVar (k := k)
  · exact varsSnocOfIntermediateField (k := k)
  · exact adjoinVariablesPreservesCoordinateLine (vk := vk)
  · exact existsCenterOfValuation_of_valuationPointProperties (vk := vk) hPt
  · exact GaussPointsOfCubes.centersOnCubesAndBlowups_of_cubeFamilyProperties (vk := vk) hL hFL hC hCubeBlowupLiesOverBlowup
  · exact cubeUniqueUpToRelabelling_of_cubeGradingDetermined (vk := vk) hL hB hCubeGradingDetermined
  · exact normsContinuousAlongGaussPoints_of_gaussPointsOfCubes (vk := vk) hL hGCu hCubeGradingDetermined

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
