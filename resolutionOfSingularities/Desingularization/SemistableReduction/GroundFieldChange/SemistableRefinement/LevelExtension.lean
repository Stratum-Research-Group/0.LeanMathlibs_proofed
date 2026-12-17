import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.FormDescent
import Desingularization.SemistableReduction.GroundFieldChange.SemistableRefinement.GoodModelRefinement

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

def LevelExtensionExists : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → FormDescentProperties g

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
