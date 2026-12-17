import Desingularization.FunctorialResolution.GradedLaurentCharts.OddChartLocalization
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.UnitMultipleSpan
section

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.span_range_units_mul {U : Type*} [CommRing U] {ι : Type*} (x v : ι → U) (hv : ∀ i, IsUnit (v i)) :
    Ideal.span (Set.range (fun i => v i * x i)) = Ideal.span (Set.range x) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨w, hw⟩ := (hv i).exists_left_inv
    have hx : x i = w * (v i * x i) := by rw [← mul_assoc, hw, one_mul]
    rw [SetLike.mem_coe, hx]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.UnitMultipleSpan
