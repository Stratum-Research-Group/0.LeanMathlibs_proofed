import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.WoundOfReduction
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ReductionOfWound
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

theorem isWound_of_transcendence {p : ℕ} [Fact p.Prime] (hIsSeparablyWound : DimensionThree.IsSeparablyWound.{u} p) : traceOfWound.{u} p :=
  ⟨fun _ _ _ _ _ _ _ T _ _ _ u b M I hT hu hub hMd hMt hI =>
    WoundTorus.isWound_of_reduction hIsSeparablyWound T u b M I hT hu hub hMd hMt hI,
   fun _ _ _ _ _ _ u c M M' I hu hc hM hM' hW hI =>
    WoundTorus.reduction_of_isWound hIsSeparablyWound u c M M' I hu hc hM hM' hW hI⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
