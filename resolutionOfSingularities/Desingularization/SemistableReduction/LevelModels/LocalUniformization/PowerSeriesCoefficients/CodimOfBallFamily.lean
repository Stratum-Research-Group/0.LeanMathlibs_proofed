import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BlowupCodimensionOfGaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentationCodim
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimRankAtBallPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RankConditionTransportToCube
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentationCoeffSmall
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AppendedPairTranscendence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RankConditionAppendTranscendental
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem codimLEOfBallFamily_of_gaussNormProperties (hG : BallFamilies.GaussNormProperties vk) (hGam : BallFamilies.GaussPointProperties vk) (hCh : BallFamilies.ChainProperties vk) (hSA : BallFamilies.CoeffSpanProperties vk)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate vk) (hKp : BallFamilies.CoeffPreservationProperties vk) (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hP : CommutativeAlgebra.ValuationPointProperties vk)
    (hI : CommutativeAlgebra.IdealSheafProperties vk) (hM : CommutativeAlgebra.ModelProperties vk) (hNb : CommutativeAlgebra.NormalizedBlowupProperties vk) (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk)
    (hTermMemMonomialsAndNonUnitIff : CommutativeAlgebra.LogCharts.TermMemMonomialsAndNonUnitIff vk) (hNV : GlobalPrincipalization.BlowupOfVarietyIsVariety vk) (hIcl : CommutativeAlgebra.IntegralClosureOfIdealProperties vk) (hTP : CommutativeAlgebra.LogCharts.TaylorMapExistsUnique vk)
    (hPowerSeriesExtension : BallFamilies.PowerSeriesExtensionProperties vk) (hST : BallFamilies.LogSubmersiveTaylorSubstitution vk) (hStabilityProperties : BallFamilies.StabilityProperties vk) (hLF : CubeTowers.LocalizationProperties vk) (hT : BallFamilies.TorusPresentationProperties vk)
    (hBallPresentationProperties : BallFamilies.BallPresentationProperties vk) (hVT : CommutativeAlgebra.ValuativeTest vk) (hCC : CommutativeAlgebra.CoeffVectorsFiniteSpanOfCommonLevel vk) : CubeTowers.CodimLEOfBallFamily vk :=
  have hRC := rankConditionImpliesCodimLE_of_modelProperties vk hExistsUniqueGaussPoint hGam hM hI
  have hCR := codimLEImpliesRankCondition_of_gaussNormProperties vk hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb hCC
  codimLE_ballPresentation_of_codimRankAtBallPoint vk hB hM hLF (codimZeroOfUnitRadius_of_rankConditionImpliesCodimLE vk hB hV hI hIcl hM hTP hTermMemMonomialsAndNonUnitIff hKp hCh hSA hPowerSeriesExtension hST hStabilityProperties hRC) hRC hCh hT hSA
    (rankConditionAppendTranscendental vk) (codimRankAtBallPoint_of_codimLEStableUnderBlowup vk hM (codimLEStableUnderBlowup_of_existsUniqueGaussPoint vk hB hV hI hP hM hNV hExistsUniqueGaussPoint) hCR)
    (rankConditionTransportsToCube_of_cubeWordsExtend vk hB hV hCh hT (cubeWordsExtend vk) (rankConditionMap vk) (rankConditionAddVariables vk))
    (ballPresentationCoeffSmall_of_ballPresentationProperties vk hBallPresentationProperties hB hV hNb hI)
    (appendedPairTranscendenceHypotheses_of_ballPresentationProperties vk hB hV hI hNb hVT hIcl hP hM hLF hCh hSA hPowerSeriesExtension hBallPresentationProperties)
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
