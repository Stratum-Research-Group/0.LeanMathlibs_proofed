import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.HorizontalClosureCoherence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.CoherentHorizontalClosure
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem isCoherentClosureOfHorizontal_valuation {kk : Type u} [Field kk] (g : RankOneBase kk) : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsCoherentClosureOfHorizontal g.vE :=
  fun _ _ _ W ξ hW hξ hne hc => isCoherentIdealSheaf_closureIdeal_of_isUnitIn W ξ hW hξ hne hc

end Desingularization.SemistableReduction.LevelIdeals
