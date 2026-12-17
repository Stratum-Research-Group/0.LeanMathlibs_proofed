import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.RegularModelOfCenter
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableModels.SemistableReductionData
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableModels.SemistableModelExistence
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.Henselization.HenselLemmaKrasner
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.DescentAndExpansion
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion

theorem semistable_bound_forall : ExistsRegularModelOfCenterForAll.{u} := by
  intro p _ k _ _ Ω _ _ _ w _ hg hp1 ϑ _ _
  have : IsAlgClosed k := hg.1
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := Desingularization.SemistableReduction.RegularModels.InfinitePerfectField.instInfinitePerfectFieldOfIsAlgClosed k
  have hw : ValuedFieldExtensions.trivialValuation k Ω w := Or.inr hg
  have hs := Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.SemistableModel.exists_semistableReduction (p := p) hw (ValuationCharts.ChartConstruction.exists_standard_form hg) (ChartExpansion.SemistableModelExistence.torsion_eq hg)
    (expansion_semistableReduction hw (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.Valuations.HenselLemma.hensel_lemma p hw))
    (rootCount_le (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.SemistableModel.exists_semistableModel (k := k) hp1 (ValuedFieldExtensions.AlgebraicallyClosedValuedField.newtonPolygon_slopes hw)))
    (count_le_potential_bound hw) (ChartExpansion.SemistableModelExistence.isSemistable_of_baseChange hg)
    (ChartExpansion.SemistableModelExistence.uniformizer_dvd hg) (ValuationCharts.ChartConstruction.refine hg)
  intro l v a j ψ hLocalUniformization hSt hψ hCf hj hAD hno hBelow K hK A hA Ψ hΨ
  obtain ⟨C, hgood, hb, hm⟩ := hs l v 0 a j ψ hLocalUniformization hSt hψ hCf hj l.zero_mem
    (by simpa using hno) (Or.inl rfl) hAD.1 hAD.2.2.2.1 hBelow K hK A hA Ψ hΨ
  rw [sub_zero] at hb
  exact ⟨C, hgood, hb, hm rfl⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness
