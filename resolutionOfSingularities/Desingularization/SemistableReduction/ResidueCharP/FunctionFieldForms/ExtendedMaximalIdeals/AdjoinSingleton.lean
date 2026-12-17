import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FractionNumerator
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FunctionFieldForm.uniformizerForm_mem_integerImage (L : FunctionFieldForm g K) : L.uniformizerForm ∈ L.integerImage := ⟨L.ϖ, L.mem, L.lt.le, L.inclusion_uniformizerForm⟩

end

end Desingularization.SemistableReduction.LevelIdeals
