import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.AdjoinLevelRing
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FreeBasisExtension
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LinearDisjointSymm
open Polynomial

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isIdealDefinedOver_spanImage (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (T : Set L.formField) : IsIdealDefinedOver L R (L.spanImage R T) := by
  unfold IsIdealDefinedOver FunctionFieldForm.spanImage FunctionFieldForm.comapSet Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  apply Set.Subset.antisymm
  · apply Submodule.span_mono
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, Submodule.subset_span ⟨y, hy, rfl⟩, rfl⟩
  · apply Submodule.span_le.2
    rintro _ ⟨y, hy, rfl⟩
    exact hy
end

end Desingularization.SemistableReduction.LevelSubrings
