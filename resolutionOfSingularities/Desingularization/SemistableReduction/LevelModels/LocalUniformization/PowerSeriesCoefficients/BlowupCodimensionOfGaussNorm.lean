import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionRankOfGaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionBoundBlowupGoodLocus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionStableUnderBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimZeroMonomialIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimZeroOfUnitRadius
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.MaximalIdealMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.MonomialIntegralClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimZeroOfUnitBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem oneMemOfCodimZeroMonomialIdeal_of_gaussNormProperties (hG : BallFamilies.GaussNormProperties vk) (hGam : BallFamilies.GaussPointProperties vk) (hCh : BallFamilies.ChainProperties vk) (hSA : BallFamilies.CoeffSpanProperties vk)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate vk) (hKp : BallFamilies.CoeffPreservationProperties vk) (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hP : CommutativeAlgebra.ValuationPointProperties vk)
    (hI : CommutativeAlgebra.IdealSheafProperties vk) (hM : CommutativeAlgebra.ModelProperties vk) (hNb : CommutativeAlgebra.NormalizedBlowupProperties vk) (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk)
    (hGO : GlobalPrincipalization.GoodLocusIsOpen vk) (hBall : BallFamilies.BallPresentationProperties vk) (hMonomialEqUnitMulTerm : CommutativeAlgebra.LogCharts.MonomialEqUnitMulTerm vk) (hTermMemMonomialsAndNonUnitIff : CommutativeAlgebra.LogCharts.TermMemMonomialsAndNonUnitIff vk)
    (hCC : CommutativeAlgebra.CoeffVectorsFiniteSpanOfCommonLevel vk) : OneMemOfCodimZeroMonomialIdeal vk := by
  have hCR := codimLEImpliesRankCondition_of_gaussNormProperties vk hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb hCC
  have hR0 := maximalIdealMonomialOfCodimZero vk hB hV hI hM hSA hCh hGam hKp hGD hMonomialEqUnitMulTerm hTermMemMonomialsAndNonUnitIff
  exact oneMemOfCodimZeroMonomialIdeal_of_codimLEImpliesRankCondition vk hExistsUniqueGaussPoint hGO hCR hR0 hGD hGam hCh hSA hKp hBall hB hI hM hV

theorem codimBoundBlowupAndGoodLocus_of_gaussNormProperties (hG : BallFamilies.GaussNormProperties vk) (hGam : BallFamilies.GaussPointProperties vk) (hCh : BallFamilies.ChainProperties vk) (hSA : BallFamilies.CoeffSpanProperties vk)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate vk) (hKp : BallFamilies.CoeffPreservationProperties vk) (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hP : CommutativeAlgebra.ValuationPointProperties vk)
    (hI : CommutativeAlgebra.IdealSheafProperties vk) (hM : CommutativeAlgebra.ModelProperties vk) (hNb : CommutativeAlgebra.NormalizedBlowupProperties vk) (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk)
    (hGO : GlobalPrincipalization.GoodLocusIsOpen vk) (hBall : BallFamilies.BallPresentationProperties vk) (hMonomialEqUnitMulTerm : CommutativeAlgebra.LogCharts.MonomialEqUnitMulTerm vk) (hTermMemMonomialsAndNonUnitIff : CommutativeAlgebra.LogCharts.TermMemMonomialsAndNonUnitIff vk)
    (hNV : GlobalPrincipalization.BlowupOfVarietyIsVariety vk) (hIcl : CommutativeAlgebra.IntegralClosureOfIdealProperties vk) (hTP : CommutativeAlgebra.LogCharts.TaylorMapExistsUnique vk) (hPowerSeriesExtension : BallFamilies.PowerSeriesExtensionProperties vk)
    (hST : BallFamilies.LogSubmersiveTaylorSubstitution vk) (hStabilityProperties : BallFamilies.StabilityProperties vk) (hCC : CommutativeAlgebra.CoeffVectorsFiniteSpanOfCommonLevel vk) : GlobalPrincipalization.CodimBoundBlowupAndGoodLocus vk := by
  have ha := codimLEStableUnderBlowup_of_existsUniqueGaussPoint vk hB hV hI hP hM hNV hExistsUniqueGaussPoint
  have hb := oneMemOfCodimZeroMonomialIdeal_of_gaussNormProperties vk hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb hExistsUniqueGaussPoint hGO hBall hMonomialEqUnitMulTerm hTermMemMonomialsAndNonUnitIff hCC
  have hc := codimZeroOfUnitRadius_of_rankConditionImpliesCodimLE vk hB hV hI hIcl hM hTP hTermMemMonomialsAndNonUnitIff hKp hCh hSA hPowerSeriesExtension hST hStabilityProperties
    (rankConditionImpliesCodimLE_of_modelProperties vk hExistsUniqueGaussPoint hGam hM hI)
  exact codimBoundBlowupAndGoodLocus_of_codimLEStableUnderBlowup vk ha hb hc

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
