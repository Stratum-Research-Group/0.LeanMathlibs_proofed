import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.AdjoinSingleton
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegersSplit
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LinearIndependenceOverFieldForm
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isIdealDefinedOverForm_extendIdeal_subalgebra (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (T : Set L.FormField) : IsIdealDefinedOverForm L R (L.extendIdeal R T) := by
  unfold IsIdealDefinedOverForm FunctionFieldFormOver.extendIdeal FunctionFieldFormOver.restrictSet Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  apply Set.Subset.antisymm
  · apply Submodule.span_mono
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, Submodule.subset_span ⟨y, hy, rfl⟩, rfl⟩
  · apply Submodule.span_le.2
    rintro _ ⟨y, hy, rfl⟩
    exact hy
end

end Desingularization.SemistableReduction.LevelIdeals
