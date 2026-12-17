import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.StarIdealGeneration
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isUnitIn_of_one_mem_radicalIn {R : Subalgebra k K} {m : K} (h : (1 : K) ∈ radicalIn R {m}) (hm : m ∈ R) : IsUnitIn R m := by
  obtain ⟨-, n, hn⟩ := h
  rw [one_pow] at hn
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hn
  have hg' : (g : K) * m = 1 := hg
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg'
    exact zero_ne_one hg'
  refine ⟨hm, hm0, ?_⟩
  have hinv : m⁻¹ = (g : K) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hm0]
    exact hg'
  rw [hinv]
  exact g.2

theorem one_mem_radicalIn_of_isUnitIn {R : Subalgebra k K} {m : K} (h : IsUnitIn R m) : (1 : K) ∈ radicalIn R {m} :=
  ⟨R.one_mem, 1, by
    rw [one_pow]
    exact Submodule.mem_span_singleton.mpr ⟨⟨m⁻¹, h.2.2⟩, by change m⁻¹ * m = 1; exact inv_mul_cancel₀ h.2.1⟩⟩

theorem one_mem_pullback_of_one_mem_radicalIn {X : PointSpace k K} {π₀ : IdealSheaf k K} {R : Subalgebra k K} (h : (1 : K) ∈ radicalIn R (pullback X π₀ R)) :
    (1 : K) ∈ pullback X π₀ R := by
  obtain ⟨-, n, hn⟩ := h
  rw [one_pow] at hn
  unfold spanIn at hn
  unfold pullback spanIn at hn ⊢
  rwa [Submodule.span_eq] at hn

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision
