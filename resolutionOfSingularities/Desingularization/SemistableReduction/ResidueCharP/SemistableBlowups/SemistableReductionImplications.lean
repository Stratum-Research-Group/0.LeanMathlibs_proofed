import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.SemistableBlowupDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PatchingAndBoundingIdeals
universe u

namespace Desingularization.SemistableReduction.LevelIdeals

instance RankOneBase.instIsAlgClosedValuedField {kk : Type u} [Field kk] (g : RankOneBase kk) : IsAlgClosed g.Eb := g.ground.1

end Desingularization.SemistableReduction.LevelIdeals
