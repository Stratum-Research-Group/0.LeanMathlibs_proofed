import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LogCoordinateBoundary
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LogCoordinateLevel
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.TaylorCoefficients
import Desingularization.SemistableReduction.GroundFieldChange.LevelExtension.AlgClosedCharZero.LocalConditionOfReductions

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

theorem localCondition_of_isAlgClosed_of_charZero (hC : LogCoordDescendsToLevel.{u}) (hcoh : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsCoherentAtChartsAndPoints vk) {kk : Type u} [Field kk]
    [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb] (hBg : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorStableIdealEqSpanTerms g.vE :=
  localCondition_of_isAlgClosed_of_reductions hC existsLevelContainingLogCoord taylorMapCoeffRestriction hcoh g hBg

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
