import Desingularization.SemistableReduction.ResidueCharP.Dilatations.GoodIdeal
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ClosureIdealCoherence
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
variable {kk : Type u} [Field kk]

section
variable {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}

theorem uniformizerForm_mem_subalgebra (S : Subalgebra L.valuation.integer L.FormField) : L.uniformizerForm ∈ S :=
  S.algebraMap_mem (⟨L.subfieldUniformizer, le_of_lt L.lt⟩ : L.valuation.integer)

theorem uniformizerForm_ne_zero_of_functionFieldForm : L.uniformizerForm ≠ 0 := by
  unfold FunctionFieldFormOver.uniformizerForm
  rw [Ne, map_eq_zero]
  exact fun h => L.ne (congrArg Subtype.val h)

theorem ne_top_of_vertical {ξ : Subalgebra L.valuation.integer L.FormField} (h : IsInClosedFiber L ξ) : ξ ≠ ⊤ := by
  rintro rfl
  exact h.2 ⟨h.1, uniformizerForm_ne_zero_of_functionFieldForm, Algebra.mem_top⟩

theorem uniformizerForm_mem_cl_of_vertical {ξ : Subalgebra L.valuation.integer L.FormField} (h : IsInClosedFiber L ξ) (S : Subalgebra L.valuation.integer L.FormField) :
    L.uniformizerForm ∈ closureIdeal ξ S := ⟨uniformizerForm_mem_subalgebra S, fun _ => h⟩

end

end Desingularization.SemistableReduction.LevelIdeals
