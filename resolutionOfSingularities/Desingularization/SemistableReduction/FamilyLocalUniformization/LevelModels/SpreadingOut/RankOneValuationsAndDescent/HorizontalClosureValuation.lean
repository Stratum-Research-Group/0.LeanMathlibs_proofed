import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ClosureIdealCoherence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.CoherentHorizontalClosure
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem isCoherentClosureOfHorizontal_valuation {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsCoherentClosureOfHorizontal g.vE :=
  fun _ _ _ W ξ hW hξ hne hc => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isCoherentIdealSheaf_closureIdeal_of_isUnitIn W ξ hW hξ hne hc

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
