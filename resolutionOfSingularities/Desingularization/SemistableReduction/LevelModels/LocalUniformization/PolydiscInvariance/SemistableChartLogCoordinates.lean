import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TranslationBallStandardEtale
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FramedSemistableRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MonomialsOfFramedRings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

theorem semistableChartLogCoordinates (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hA : CoeffSpanProperties vk) (hB : SpecLocalizationProperties vk) (hP : LogCharts.DimensionFormulaPoint vk) (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk)
    (hT : LogCharts.TaylorMapExistsUnique vk) (hS : LogCharts.LogCoordIsSeparatingTranscendenceBasis vk) (hGC : LogCharts.LogChartNearGoodPoint vk) (hYP : LogCharts.FreeParameterPrime vk) : SemistableChartLogCoordinates vk :=
  ⟨SemistableChartLogCoordinates.exists_logCoordinates_of_numFrame_eq_zero vk, SemistableChartLogCoordinates.exists_framedSemistableRing_of_isSemistable vk, SemistableChartLogCoordinates.isMonomial_properties_of_monomialEqUnitMulTerm vk hB hP hMonomialEqUnitMulTerm hYP, AdjoinVariablesLocalization.exists_isTranslationBall_and_isStandardEtale vk hA hB hT hS hGC,
    AdjoinVariablesLocalization.exists_framedSemistableRing_localization_adjoin vk hB⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
