import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.ExtendedCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicCompleteSpanTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.AdicCompleteIdeals
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.exists_adic_complete_ideal (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) :
    ∃ J : Ideal (WittVector p O), IsAdicComplete J (WittVector p O) ∧ ξ ∈ J := by
  obtain ⟨a, w, ha, -, rfl⟩ := h
  by_cases ha0 : a = 0
  · refine ⟨Ideal.span {(p : WittVector p O)}, inferInstance, ?_⟩
    rw [ha0, WittVector.teichmuller_zero, zero_add]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · refine ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.isAdicComplete_span_p_teichmuller Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete Vp) a ha0 ha, ?_⟩
    exact Ideal.add_mem _ (Ideal.subset_span (by simp))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.not_isUnit_mk (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ x : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (hx : Vp.v (x.coeff 0) < 1) :
    ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {ξ}) x) := by
  rintro ⟨u, hu⟩
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (WittVector p O ⧸ Ideal.span {ξ})ˣ).1
  have h1 : Ideal.Quotient.mk (Ideal.span {ξ}) (x * y) = 1 := by
    rw [map_mul, hy, ← hu]; exact u.mul_inv
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {ξ})), Ideal.Quotient.eq, Ideal.mem_span_singleton] at h1
  obtain ⟨z, hz⟩ := h1
  have e := congrArg (WittVector.constantCoeff : WittVector p O →+* O) hz
  rw [map_sub, map_mul, map_mul, map_one] at e
  simp only [WittVector.constantCoeff_apply] at e
  have h2 : Vp.v (1 : O) ≤ max (Vp.v (x.coeff 0 * y.coeff 0)) (Vp.v (ξ.coeff 0 * z.coeff 0)) := by
    have : (1 : O) = x.coeff 0 * y.coeff 0 - ξ.coeff 0 * z.coeff 0 := by rw [← e]; ring
    rw [this]; exact Vp.v.map_sub _ _
  rw [map_one] at h2
  have h3 : Vp.v (x.coeff 0 * y.coeff 0) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (Vp.le_one _)) hx
  have h4 : Vp.v (ξ.coeff 0 * z.coeff 0) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (Vp.le_one _)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.valuation_coeff_zero_lt_one Vp hξ)
  exact absurd h2 (not_le.2 (max_lt h3 h4))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.valuation_coeff_zero_monomial_lt_one {V : Scheme.{u}} (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) : Vp.v ((j (∏ i, χ.C.coord i ^ χ.C.α i)).coeff 0) < 1 := by
  obtain ⟨⟨τ, hl1, -, hl3⟩, -⟩ := h
  have e : (j (∏ i, χ.C.coord i ^ χ.C.α i)).coeff 0 = ∏ i, ((j (χ.C.coord i)).coeff 0) ^ χ.C.α i := by
    rw [← WittVector.constantCoeff_apply, map_prod, map_prod]
    simp [map_pow, WittVector.constantCoeff_apply]
  rw [e, map_prod]
  refine lt_of_le_of_lt ?_ (by rw [map_prod] at hl3; exact hl3)
  refine Finset.prod_le_prod₀ (fun _ _ => zero_le) fun i _ => ?_
  rw [map_pow, map_pow]
  by_cases hi : i ∈ χ.C.xs
  · obtain ⟨w, -, hw⟩ := hl1 i hi
    refine pow_le_pow_left₀ zero_le ?_ _
    rw [hw, ← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, map_mul]
    exact mul_le_of_le_one_right zero_le (Vp.le_one _)
  · rw [χ.C.α_zero i hi, pow_zero, pow_zero]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.AdicCompleteIdeals
