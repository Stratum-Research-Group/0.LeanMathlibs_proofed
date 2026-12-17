import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.TranscendenceDegreeFormField
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MaximalIdealSpan
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem trdeg_subfield_formField_eq (L : FunctionFieldForm g K) : Algebra.trdeg L.E L.FormField = Algebra.trdeg g.Eb K :=
  trdeg_formField_eq_trdeg_valuedField L

end Desingularization.SemistableReduction.LevelIdeals.MaximalIdealSpan
