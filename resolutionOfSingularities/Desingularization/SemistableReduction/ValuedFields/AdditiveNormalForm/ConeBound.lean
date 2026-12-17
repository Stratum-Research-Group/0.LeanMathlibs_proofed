import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FramedPullbackData
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.NormedCompletionQuotient
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

theorem exists_cone_bound : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.cone.{u} := by
  intro H _ _ t U ht
  refine ⟨UltrametricQuotientNorm.completion H t U ht, inferInstance, inferInstance, UltrametricQuotientNorm.valuationRing t ht,
    UltrametricQuotientNorm.uniformizer H t U ht, UltrametricQuotientNorm.projection_surjective H t U ht, ?_, ?_⟩
  · intro x
    exact Iff.rfl
  · intro x
    exact UltrametricQuotientNorm.tendsto_projection t U ht x

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
