import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.VerticalLevelIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelStratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

theorem isPoint_of_isPointDefinedOverForm {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {W : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K}
    (hW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety W) {R : Subalgebra vk.integer K} (hR : R ∈ W) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties.exists_isAffineChart_mem_spec hW hR
  exact ⟨A, hA, hRA⟩

end Desingularization.SemistableReduction.LevelIdeals
