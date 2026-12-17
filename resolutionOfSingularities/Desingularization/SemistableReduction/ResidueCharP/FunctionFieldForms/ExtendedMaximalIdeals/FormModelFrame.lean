import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.RestrictGrading
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.AdjoinForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.LocalizationForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormsDirected
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EventuallyFormModel
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.RankOneBaseAxioms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem groundConstantForm_mem_subalgebra (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) : L.groundConstantForm ∈ S := by
  have h1 : L.valuation L.groundConstant ≤ 1 := by
    show g.vE g.π ≤ 1
    exact g.π_lt.le
  have : L.groundConstantForm = algebraMap L.valuation.integer L.FormField ⟨L.groundConstant, h1⟩ := rfl
  rw [this]
  exact S.algebraMap_mem _

theorem functionFieldForm_groundConstantForm_ne_zero (L : FunctionFieldForm g K) : L.groundConstantForm ≠ 0 := by
  have : L.groundConstant ≠ 0 := fun h => g.π_ne (congrArg Subtype.val h)
  exact (map_ne_zero _).2 this

end

end Desingularization.SemistableReduction.LevelIdeals
