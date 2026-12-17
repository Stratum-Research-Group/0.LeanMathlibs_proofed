import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.JacobianIndex
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.GroundConstantIdeal
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
theorem radical_span (S : Subalgebra vk.integer K) (T : Set K) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical S (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S T) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical S T := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  rw [Submodule.span_eq]

end

end Desingularization.SemistableReduction.LevelIdeals
