import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PowerSeriesCoefficients.FreeDirections
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit

variable {r c M : ℕ} (g : Fin M → Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c)

def _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice : AddSubgroup (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c) where
  carrier := {x | ∀ i ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections g, x.2.1 i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro a b ha hb i hi
    show a.2.1 i + b.2.1 i = 0
    rw [ha i hi, hb i hi, add_zero]
  neg_mem' := by
    intro a ha i hi
    show -a.2.1 i = 0
    rw [ha i hi, neg_zero]

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit
