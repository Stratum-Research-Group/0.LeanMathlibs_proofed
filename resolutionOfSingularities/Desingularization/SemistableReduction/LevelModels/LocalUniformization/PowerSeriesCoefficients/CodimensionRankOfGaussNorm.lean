import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionImpliesRank
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RankImpliesCodimension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionRankEquivalence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionBoundOfLift
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionBoundOfCube
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RankConditionMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeWordsExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem codimLEIffRankAtAllPoints_of_gaussNormProperties (hG : BallFamilies.GaussNormProperties vk) (hGam : BallFamilies.GaussPointProperties vk) (hCh : BallFamilies.ChainProperties vk) (hSA : BallFamilies.CoeffSpanProperties vk)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate vk) (hKp : BallFamilies.CoeffPreservationProperties vk) (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hP : CommutativeAlgebra.ValuationPointProperties vk)
    (hI : CommutativeAlgebra.IdealSheafProperties vk) (hM : CommutativeAlgebra.ModelProperties vk) (hNb : CommutativeAlgebra.NormalizedBlowupProperties vk) (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk) (hCC : CommutativeAlgebra.CoeffVectorsFiniteSpanOfCommonLevel vk) : CodimLEIffRankAtAllPoints vk :=
  codimAll_of_codimToRank_of_rankToCodim vk hM (codimLEImpliesRankCondition_of_gaussNormProperties vk hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb hCC) (rankConditionImpliesCodimLE_of_modelProperties vk hExistsUniqueGaussPoint hGam hM hI)

theorem codimBoundOfLift_of_gaussNormProperties (hG : BallFamilies.GaussNormProperties vk) (hGam : BallFamilies.GaussPointProperties vk) (hCh : BallFamilies.ChainProperties vk) (hSA : BallFamilies.CoeffSpanProperties vk)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate vk) (hKp : BallFamilies.CoeffPreservationProperties vk) (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hP : CommutativeAlgebra.ValuationPointProperties vk)
    (hI : CommutativeAlgebra.IdealSheafProperties vk) (hM : CommutativeAlgebra.ModelProperties vk) (hNb : CommutativeAlgebra.NormalizedBlowupProperties vk) (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk) (hCC : CommutativeAlgebra.CoeffVectorsFiniteSpanOfCommonLevel vk) : CodimBoundOfLift vk :=
  codimBoundOfLift_of_codimLEImpliesRankCondition vk hV hI hP hM (codimLEImpliesRankCondition_of_gaussNormProperties vk hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb hCC)
    (rankConditionImpliesCodimLE_of_modelProperties vk hExistsUniqueGaussPoint hGam hM hI) (rankConditionMap vk)

theorem codimBoundOfCube_of_gaussNormProperties (hG : BallFamilies.GaussNormProperties vk) (hGam : BallFamilies.GaussPointProperties vk) (hCh : BallFamilies.ChainProperties vk) (hSA : BallFamilies.CoeffSpanProperties vk)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate vk) (hKp : BallFamilies.CoeffPreservationProperties vk) (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hP : CommutativeAlgebra.ValuationPointProperties vk)
    (hI : CommutativeAlgebra.IdealSheafProperties vk) (hM : CommutativeAlgebra.ModelProperties vk) (hNb : CommutativeAlgebra.NormalizedBlowupProperties vk) (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk) (hCC : CommutativeAlgebra.CoeffVectorsFiniteSpanOfCommonLevel vk) : CodimBoundOfCube vk :=
  codimBoundOfCube_of_codimLEIffRankAtAllPoints vk (codimLEIffRankAtAllPoints_of_gaussNormProperties vk hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb hExistsUniqueGaussPoint hCC) (rankConditionMap vk)
    (rankConditionAddVariables vk) (cubeWordsExtend vk) hB hV
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
