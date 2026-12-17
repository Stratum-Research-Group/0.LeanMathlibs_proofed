import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BoundAtNonunitCenter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem codimLE_ballPresentation_of_codimRankAtBallPoint (hb : CommutativeAlgebra.SpecLocalizationProperties vk) (hM : CommutativeAlgebra.ModelProperties vk) (hlf : CubeTowers.LocalizationProperties vk) (hCodimZeroOfUnitRadius : CodimZeroOfUnitRadius vk)
    (hrtc : RankConditionImpliesCodimLE vk) (hch : ChainProperties vk) (htor : TorusPresentationProperties vk) (hA : CoeffSpanProperties vk) (hadd : RankConditionAppendTranscendental vk) (hAtY : BallCodimRankConditions.CodimRankAtBallPoint vk)
    (hToZ : BallCodimRankConditions.RankConditionTransportsToCube vk) (hBS : BallCodimRankConditions.BallPresentationCoeffSmall vk) (hNP : BallCodimRankConditions.AppendedPairTranscendenceHypotheses vk) : CubeTowers.CodimLEOfBallFamily vk := by
  have hstep := AgreementModNonunits.boundAtNonunitCenter_of_rankConditionTransportsToCube hb hM hch htor hA hadd hAtY hToZ hBS hNP
  exact AgreementModNonunits.codimLEOfBallFamily_of_boundAtNonunitCenter hb hM hlf hCodimZeroOfUnitRadius hrtc hstep

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
