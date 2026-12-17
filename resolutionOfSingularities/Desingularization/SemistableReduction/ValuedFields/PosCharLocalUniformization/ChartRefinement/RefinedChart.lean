import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ChartRefinement.RefinementData
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement.RefinementData

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {K : IntermediateField k Ω} {C : MonomialChart w K} (D : RefinementData C)

theorem chart_max_valuation_eq : ∀ f ∈ center w D.refinedCoordinateRing, w f < 1 → ∃ (ϖ : k) (a₀ a' : Ω) (a : Fin C.r → Ω) (b : Fin C.c → Ω),
    w (algebraMap k Ω ϖ) < 1 ∧ a₀ ∈ center w D.refinedCoordinateRing ∧ a' ∈ center w D.refinedCoordinateRing ∧ (∀ i, a i ∈ center w D.refinedCoordinateRing) ∧
    (∀ j, b j ∈ center w D.refinedCoordinateRing) ∧
    f = algebraMap k Ω ϖ * a₀ + a' * D.x0' + ∑ i, a i * D.x' i + ∑ j, b j * C.y j := by
  rintro f ⟨g, hg, h, hh, h1, rfl⟩ hf
  have hgw : w g < 1 := by rwa [map_div₀, h1, div_one] at hf
  obtain ⟨g0, hg0, a0, ha0, a, ha, hgE⟩ := D.exists_decomposition hg
  have hE := D.valuation_combination_lt_one ha0 ha
  have hg0w : w g0 < 1 := by
    have e : g0 = g - (a0 * D.x0' + ∑ i, a i * D.x' i) := by rw [hgE]; ring
    rw [e]; exact (w.map_sub _ _).trans_lt (max_lt hgw hE)
  obtain ⟨ϖ, b0, b', b, c, hϖ, hb0, hb', hb, hc, hg0E⟩ := C.max_eq g0 (bound_le_subring C hg0) hg0w
  have hR := D.subring_le
  have hhi : h⁻¹ ∈ center w D.refinedCoordinateRing := inv_mem_center (le_center _ hh) h1
  refine ⟨ϖ, b0 * h⁻¹, (b' * algebraMap k Ω D.γ₀ + a0) * h⁻¹,
    fun i => (b i * algebraMap k Ω (D.γ i) + a i) * h⁻¹, fun j => c j * h⁻¹, hϖ,
    mul_mem (hR hb0) hhi, mul_mem (add_mem (mul_mem (hR hb') (mem_of_isIntegral _ D.hle0)) (le_center _ ha0)) hhi,
    fun i => mul_mem (add_mem (mul_mem (hR (hb i)) (mem_of_isIntegral _ (D.hle i))) (le_center _ (ha i))) hhi,
    fun j => mul_mem (hR (hc j)) hhi, ?_⟩
  have e1 : ∑ i, (b i * algebraMap k Ω (D.γ i) + a i) * h⁻¹ * D.x' i =
      (∑ i, b i * C.x i + ∑ i, a i * D.x' i) * h⁻¹ := by
    rw [add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [D.heq i]; ring
  have e2 : ∑ j, c j * h⁻¹ * C.y j = (∑ j, c j * C.y j) * h⁻¹ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, div_eq_mul_inv, hgE, hg0E, D.heq0]; ring

theorem chart_residueField_isSeparable : ∀ f ∈ center w D.refinedCoordinateRing, ∃ G : (MvPolynomial (Fin C.s) (valuationRing k w))[X],
    w ((G.map (MvPolynomial.aeval C.W).toRingHom).eval f) < 1 ∧
    w ((derivative (G.map (MvPolynomial.aeval C.W).toRingHom)).eval f) = 1 := by
  rintro f ⟨g, hg, h, hh, h1, rfl⟩
  obtain ⟨g0, hg0, a0, ha0, a, ha, hgE⟩ := D.exists_decomposition hg
  obtain ⟨h0, hh0, b0, hb0, b, hb, hhE⟩ := D.exists_decomposition hh
  have hE := D.valuation_combination_lt_one ha0 ha
  have hF := D.valuation_combination_lt_one hb0 hb
  have hh0w : w h0 = 1 := by
    have e : h0 = -(b0 * D.x0' + ∑ i, b i * D.x' i) + h := by rw [hhE]; ring
    rw [e, w.map_add_eq_of_lt_right (by rwa [Valuation.map_neg, h1]), h1]
  have hhne : h ≠ 0 := by rintro rfl; simp at h1
  have hh0ne : h0 ≠ 0 := by rintro rfl; simp at hh0w
  have hf0 : g0 / h0 ∈ C.R := (subring_eq C).ge ⟨g0, hg0, h0, hh0, hh0w, rfl⟩
  obtain ⟨G, hG1, hG2⟩ := C.res_sep _ hf0
  have hd : w (g / h - g0 / h0) < 1 := by
    have e : g / h - g0 / h0 = ((a0 * D.x0' + ∑ i, a i * D.x' i) * h0 -
        (b0 * D.x0' + ∑ i, b i * D.x' i) * g0) / (h * h0) := by
      rw [div_sub_div _ _ hhne hh0ne, hgE, hhE]; ring
    rw [e, map_div₀, map_mul, h1, hh0w, mul_one, div_one]
    refine (w.map_sub _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul, hh0w, mul_one]; exact hE
    · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (D.chart_bound_le_one _ (D.bound_le hg0))).trans_lt hF
  have hW : ∀ l, w (C.W l) ≤ 1 := fun l => subring_valuation_le_one C _ (C.W_mem l)
  have hcoef : ∀ (H : (MvPolynomial (Fin C.s) (valuationRing k w))[X]) n,
      w ((H.map (MvPolynomial.aeval C.W).toRingHom).coeff n) ≤ 1 := fun H n => by
    rw [Polynomial.coeff_map]; exact valuation_aeval_le_one hW _
  exact ⟨G, residueField_isSeparable_of_isSeparable (hcoef G) (fun n => by rw [Polynomial.derivative_map]; exact hcoef _ n)
    (valuation_center_le_one D.chart_bound_le_one _ ⟨g, hg, h, hh, h1, rfl⟩) (subring_valuation_le_one C _ hf0) hd hG1 hG2⟩

theorem chart_valuations_linearIndependent : IsValueIndependent k w D.x' := by
  have hv := C.valIndep
  unfold IsValueIndependent at hv ⊢
  refine ⟨fun i hi => hv.1 i (by rw [D.heq i, hi, mul_zero]), fun a γ' hγ' he => hv.2 a
    (γ' * ∏ i, D.γ i ^ a i) (mul_ne_zero hγ' (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (D.hγ i))) ?_⟩
  rw [Valuation.comap_apply] at he ⊢
  rw [map_mul, map_mul, ← he, map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [D.heq i, map_mul, mul_zpow, map_zpow₀, map_zpow₀, mul_comm]

noncomputable def refinedUniformizer : k := C.π / (D.γ₀ * ∏ i, D.γ i)

theorem chart_prod_eq : D.x0' * ∏ i, D.x' i = algebraMap k Ω D.refinedUniformizer := by
  have hne : algebraMap k Ω D.γ₀ * ∏ i, algebraMap k Ω (D.γ i) ≠ 0 :=
    mul_ne_zero D.coord_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => D.coord_ne i)
  rw [refinedUniformizer, map_div₀, map_mul, map_prod, eq_div_iff hne, ← C.prod_eq, D.heq0,
    show ∏ i, C.x i = ∏ i, (algebraMap k Ω (D.γ i) * D.x' i) from Finset.prod_congr rfl fun i _ => D.heq i,
    Finset.prod_mul_distrib]
  ring

theorem chart_valuation_uniformizer_lt : w (algebraMap k Ω D.refinedUniformizer) < 1 := by
  rw [← D.chart_prod_eq, map_mul, map_prod]
  exact (mul_le_of_le_one_right zero_le (Finset.prod_le_one₀ (fun _ _ => zero_le)
    fun i _ => (D.hlt i).le)).trans_lt D.hlt0

theorem chart_uniformizer_ne_zero : D.refinedUniformizer ≠ 0 :=
  div_ne_zero C.pi_ne (mul_ne_zero D.h0 (Finset.prod_ne_zero_iff.2 fun i _ => D.hγ i))

noncomputable def chart : MonomialChart w K where
  r := C.r
  c := C.c
  s := C.s
  π := D.refinedUniformizer
  x0 := D.x0'
  x := D.x'
  y := C.y
  W := C.W
  R := center w D.refinedCoordinateRing
  aff := ⟨D.refinedCoordinateRing, D.isAffine, rfl⟩
  pi_ne := D.chart_uniformizer_ne_zero
  pi_lt := D.chart_valuation_uniformizer_lt
  prod_eq := D.chart_prod_eq
  x0_mem := ⟨le_center _ D.chart_distinguishedCoord_mem, D.hlt0⟩
  x_mem i := ⟨le_center _ (D.chart_coord_mem i), D.hlt i⟩
  y_mem j := ⟨D.subring_le (C.y_mem j).1, (C.y_mem j).2⟩
  W_mem l := D.subring_le (C.W_mem l)
  max_eq := D.chart_max_valuation_eq
  valIndep := D.chart_valuations_linearIndependent
  resIndep := C.resIndep
  res_sep := D.chart_residueField_isSeparable
  r_eq := C.r_eq
  s_eq := C.s_eq
  dim_eq := C.dim_eq

@[simp] theorem chart_subring : D.chart.R = center w D.refinedCoordinateRing := rfl
@[simp] theorem chart_coord : D.chart.x = D.x' := rfl
@[simp] theorem chart_distinguishedCoord : D.chart.x0 = D.x0' := rfl

end Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement.RefinementData
