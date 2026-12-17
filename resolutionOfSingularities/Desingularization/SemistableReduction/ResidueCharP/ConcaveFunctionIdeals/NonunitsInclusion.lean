import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.UniformizerForm
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem inclusion_mem_nonunitsIn_of_mem_restrictSubalgebra (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {y : L.FormField} (h : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R)) :
    L.incl y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  refine ⟨h.1, ?_⟩
  intro hu
  exact h.2 (isUnitIn_restrictSubalgebra_of_isUnitIn_inclusion L R hu)

end
end Desingularization.SemistableReduction.LevelIdeals
