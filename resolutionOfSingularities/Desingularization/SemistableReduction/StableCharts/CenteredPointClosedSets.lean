import Desingularization.SemistableReduction.StableCharts.ThirdChartNormBounds
import Desingularization.SemistableReduction.StableCharts.GaussExtensionCriteria
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]

theorem isCentredPoint_apply_mem_of_isClosed (hLH : PointsExtendToHenselization k Ω) {K : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) K) (S : Subalgebra k Ω)
    (h : C.R ≤ S) (hS : (S : Set Ω) = localHenselization (normValuation Ω) C.R) (π : S →ₐ[k] Ω) (hπ : IsCentredPoint S ![] π)
    (E : Subfield Ω) (hE : IsClosed (E : Set Ω)) (hChartImageMem : ∀ f : C.R, π (Subalgebra.inclusion h f) ∈ E) :
    ∀ z, π z ∈ E := by
  obtain ⟨-, -, h3⟩ := hLH K C S h hS
  intro z
  obtain ⟨F, z₀, -, hF, hFz⟩ := h3 z
  rw [← hFz π hπ]
  let π₀ : C.R →+* Ω := ((π.comp (Subalgebra.inclusion h) : C.R →ₐ[k] Ω) : C.R →+* Ω)
  have hval : ∀ f, π₀ f = π (Subalgebra.inclusion h f) := fun _ => rfl
  have hle : ∀ f, ‖π₀ f‖ ≤ 1 := fun f => by rw [hval]; exact (hπ.1 _).1
  have hAdm : Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {f : C.R | ‖(f : Ω)‖ < 1}) π₀ := by
    refine ⟨hle, fun f hf => ?_⟩
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rw [hval]; exact (hπ.1 _).2 hx
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
    | smul x y _ hy =>
      rw [smul_eq_mul, map_mul, norm_mul]
      calc ‖π₀ x‖ * ‖π₀ y‖ ≤ 1 * ‖π₀ y‖ := mul_le_mul_of_nonneg_right (hle x) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hy
  exact isHenselianFunctionWithResidue_apply_mem_of_isClosed hF E hE π₀ hAdm hChartImageMem

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
