import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ChartFromBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.VisibleDescent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.LocalModel
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ChainDataAtGaussPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointUnitRadius
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BallConditionOfWeightedBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TaylorMutualSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedBoundCommutes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.UniqueGaussPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointInvariantOfUnitRadius
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.LogBallRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BallMoveBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ScaledDeformationNormalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.AwayNormalLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.DenominatorDividingPower
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem consequence_of_logTaylorCalculus_and_weightedBound (hBase : CommutativeAlgebra.SpecLocalizationProperties vk) (hB : BallFamilies.PowerSeriesExtensionProperties vk) (hL : CubeTowers.AlgebraicLemmas vk) (hFC : CubeTowers.FamilyLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk)
    (hV : CommutativeAlgebra.VarietyProperties vk) (hM : CommutativeAlgebra.ModelProperties vk) (hVT : CommutativeAlgebra.ValuativeTest vk) (hGC : CommutativeAlgebra.LogCharts.LogChartNearGoodPoint vk) (hCG : CommutativeAlgebra.LogCharts.PointsOfLogChartGood vk)
    (hTP : CommutativeAlgebra.LogCharts.TaylorMapExistsUnique vk) (hRp : CommutativeAlgebra.LogCharts.GaussNormCoeffSpanOfSubstReparam vk) (hVarietyIsAdmissibleBlowup : ValuationSpaceFamilies.StableBlowupConditions.VarietyIsAdmissibleBlowup vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (hBU : BoundedOnBlowupAndDivisors vk) (hCond : NormConstantOnBallIff vk) :
    RhoCharacterization vk :=
  rhoCharacterization_of_existsGaussPoint (vk := vk) hL hFC hC hWeightedBoundProperties hBU hCond
    (RhoCharacterization.taylorMapsAreMutualSubstitutions (vk := vk) hBase hV hM hVT hGC hCG hTP hRp)
    (RhoCharacterization.weightedBoundCommutes_of_weightedBoundProperties (vk := vk) hWeightedBoundProperties hB)
    (RhoCharacterization.existsGaussPoint_of_existsUniqueGaussPoint (vk := vk) hExistsUniqueGaussPoint hVarietyIsAdmissibleBlowup)
    (RhoCharacterization.gaussPointMemTube_of_existsUniqueGaussPoint (vk := vk) hExistsUniqueGaussPoint hVarietyIsAdmissibleBlowup)

theorem consequences_of_separableAlgebraicityOfWords (hBase : CommutativeAlgebra.SpecLocalizationProperties vk) (hA : BallFamilies.CoeffSpanProperties vk) (hB : BallFamilies.PowerSeriesExtensionProperties vk) (hKeep : BallFamilies.CoeffPreservationProperties vk)
    (hL : CubeTowers.AlgebraicLemmas vk) (hFC : CubeTowers.FamilyLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk)
    (hPt : CommutativeAlgebra.ValuationPointProperties vk) (hG : BallFamilies.GaussNormProperties vk) (hN : CommutativeAlgebra.NormalizedBlowupProperties vk) (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate vk) (hCB : BallFamilies.MoveCommutesWithBall vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hM : CommutativeAlgebra.ModelProperties vk)
    (hI : CommutativeAlgebra.IdealSheafProperties vk) (hClG : CommutativeAlgebra.ExtendByClosureProperties vk) (hCh : BallFamilies.ChainProperties vk) (hSt : BallFamilies.StabilityProperties vk) (hCL : BallFamilies.ChainLiftsToBlowup vk) (hEU : BallFamilies.StrictlyStableIdealExtends vk)
    (hVT : CommutativeAlgebra.ValuativeTest vk) (hGC : CommutativeAlgebra.LogCharts.LogChartNearGoodPoint vk) (hCG : CommutativeAlgebra.LogCharts.PointsOfLogChartGood vk) (hTP : CommutativeAlgebra.LogCharts.TaylorMapExistsUnique vk) (hRp : CommutativeAlgebra.LogCharts.GaussNormCoeffSpanOfSubstReparam vk)
    (hVarietyIsAdmissibleBlowup : ValuationSpaceFamilies.StableBlowupConditions.VarietyIsAdmissibleBlowup vk) (hSm : BallFamilies.LogSubmersiveOfUnitLogJacobian vk) (hNF : CommutativeAlgebra.NormalizationFinite vk)
    (hCF : ContractionFGOfConstantMem vk)
    (hWeightedBoundProperties : WeightedBoundProperties vk) (hBU : BoundedOnBlowupAndDivisors vk) (hRS : SemistableChartLogCoordinates vk) (hAW : SeparableAlgebraicityOfWords vk) :
    ChartFromBlowup vk ∧ MapsCoeffsIntoDescends vk ∧ VisibleDescends vk ∧ PreservedIdealFromStableIdeal vk ∧ ChainDataAtGaussPoint vk ∧ GaussPointInvariantOfUnitRadius vk ∧ NormConstantOnBallIff vk ∧ RhoCharacterization vk ∧ LogBallRingProperty vk ∧ PreservesNormalizationLocalizations vk ∧
      ScaledDeformationMapsCoeffsIntoNormalization vk ∧ AwayCoherentNormalLocalization vk ∧ ScaledMapsCoeffsIntoOfDenominatorDividingPow vk := by
  have hCond : NormConstantOnBallIff vk := consequence_of_weightedBoundProperties (vk := vk) hL hC hWeightedBoundProperties hBU hA
  have hRF : RhoCharacterization vk := consequence_of_logTaylorCalculus_and_weightedBound vk hBase hB hL hFC hC hExistsUniqueGaussPoint hV hM hVT hGC hCG hTP hRp hVarietyIsAdmissibleBlowup hWeightedBoundProperties hBU hCond
  exact ⟨chartFromBlowup_of_normalizedBlowupProperties (vk := vk) hBase hPt hG hKeep hA hN hRS hGD hCF,
    mapsCoeffsIntoDescends_of_coeffSpanProperties (vk := vk) hA,
    visibleDescends_of_coeffSpanProperties (vk := vk) hA hBase hCB,
    SemistableBlowups.existsLocalModel (vk := vk) hBase hV hM hN hI hClG hCh hSt hCL hEU,
    SemistableBlowups.chainDataAtGaussPoint_of_existsUniqueGaussPoint (vk := vk) hBase hV hM hI hPt hCh hExistsUniqueGaussPoint hWeightedBoundProperties hAW,
    RhoCharacterization.gaussPointInvariantOfUnitRadius_of_familyLemmas (vk := vk) hL hFC,
    hCond,
    hRF,
    logBallRingProperty_of_rhoCharacterization k (vk := vk) hL hFC hSm hRF,
    preservesNormalizationLocalizations_of_normalizationFinite (vk := vk) hBase hNF hKeep hA,
    scaledDeformationMapsCoeffsIntoNormalization_of_coeffSpanProperties (vk := vk) hA hB hKeep hBase,
    awayCoherentNormalLocalization (vk := vk) hBase,
    scaledMapsCoeffsIntoOfDenominatorDividingPow_of_coeffSpan (vk := vk) hA⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
