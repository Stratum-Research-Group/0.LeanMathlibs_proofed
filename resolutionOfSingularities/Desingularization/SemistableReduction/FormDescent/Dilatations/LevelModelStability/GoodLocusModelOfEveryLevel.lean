import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelGoodLocus
import Desingularization.SemistableReduction.FormDescent.Dilatations.GoodLocusModelStars
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
variable {kk : Type u} [Field kk]

theorem normalizedBlowupIsGoodLocusModel_of_everyLevel (g : RankOneBase kk) (hNL : NormalizedBlowupAtEveryLevel g) : NormalizedBlowupIsGoodLocusModel g := by
  intro A L φs hL hG
  refine ⟨hG.mod, fun S hS => hS.2, ?_⟩
  exact ((hNL L).var hL.var hG.mod.idl).2.2.1

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
