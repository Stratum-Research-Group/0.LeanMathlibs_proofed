import Desingularization.SemistableReduction.ImmediateRadicialExtensions.VirtualCoordinateDefs
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.DistanceToSubfield

variable {M : Type u} [NormedField M] [IsUltrametricDist M]

lemma distToSubfield_le_norm_sub (a : M) (E : Subfield M) (c : M) (hc : c ∈ E) : distToSubfield a E ≤ ‖a - c‖ := by
  unfold distToSubfield
  exact ciInf_le (⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩) (⟨c, hc⟩ : E)

lemma distToSubfield_lt_of_norm_sub_le (E : Subfield M) (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ E, ‖x - c‖ < ‖x‖)
    (a c : M) (hc : c ∈ E) (r : ℝ) (hr : 0 < r) (h : ‖a - c‖ ≤ r) : distToSubfield a E < r := by
  by_cases h0 : a - c = 0
  · calc distToSubfield a E ≤ ‖a - c‖ := distToSubfield_le_norm_sub a E c hc
      _ = 0 := by rw [h0, norm_zero]
      _ < r := hr
  · obtain ⟨c', hc', hlt⟩ := himm (a - c) h0
    calc distToSubfield a E ≤ ‖a - (c + c')‖ := distToSubfield_le_norm_sub a E _ (E.add_mem hc hc')
      _ = ‖a - c - c'‖ := by rw [sub_add_eq_sub_sub]
      _ < ‖a - c‖ := hlt
      _ ≤ r := h

end Desingularization.SemistableReduction.AlgClosedValuedFields.DistanceToSubfield
