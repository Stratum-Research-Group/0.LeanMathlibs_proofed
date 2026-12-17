import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedChartWindows
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.InfimumDistance

variable {M : Type u} [NormedField M] [IsUltrametricDist M]

lemma infDist_le (a : M) (E : Subfield M) (c : M) (hc : c ∈ E) : differential a E ≤ ‖a - c‖ := by
  unfold differential
  exact ciInf_le (⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩) (⟨c, hc⟩ : E)

lemma infDist_lt_of_attained (E : Subfield M) (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ E, ‖x - c‖ < ‖x‖)
    (a c : M) (hc : c ∈ E) (r : ℝ) (hr : 0 < r) (h : ‖a - c‖ ≤ r) : differential a E < r := by
  by_cases h0 : a - c = 0
  · calc differential a E ≤ ‖a - c‖ := infDist_le a E c hc
      _ = 0 := by rw [h0, norm_zero]
      _ < r := hr
  · obtain ⟨c', hc', hlt⟩ := himm (a - c) h0
    calc differential a E ≤ ‖a - (c + c')‖ := infDist_le a E _ (E.add_mem hc hc')
      _ = ‖a - c - c'‖ := by rw [sub_add_eq_sub_sub]
      _ < ‖a - c‖ := hlt
      _ ≤ r := h

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.InfimumDistance
