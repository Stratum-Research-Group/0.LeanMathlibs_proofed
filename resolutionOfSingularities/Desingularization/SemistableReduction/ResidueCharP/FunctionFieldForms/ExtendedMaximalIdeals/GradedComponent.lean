import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

def FunctionFieldForm.gradedComponent (L : FunctionFieldForm g K) {j : ℕ} (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading g.vE K j) (l : Fin j → ℤ) : Submodule L.E L.FormField where
  carrier := {x | L.incl x ∈ G.pc l}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, map_add] at *; exact (G.pc l).add_mem ha hb
  zero_mem' := by simp only [Set.mem_setOf_eq, map_zero]; exact (G.pc l).zero_mem
  smul_mem' := fun c x hx => by
    simp only [Set.mem_setOf_eq, Algebra.smul_def, map_mul, L.compat] at *
    rw [← Algebra.smul_def]; exact (G.pc l).smul_mem _ hx
end

end Desingularization.SemistableReduction.LevelIdeals
