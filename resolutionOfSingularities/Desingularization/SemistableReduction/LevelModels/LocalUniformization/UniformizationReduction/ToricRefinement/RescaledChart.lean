import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ToricRefinement.ChartRescaling
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement.ChartRescaling

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {K : IntermediateField k Ω} {C : ValuationChart w K} (D : ChartRescaling C)

theorem exists_eq_pi_mul_add_coord_mul_of_valuation_lt_one : ∀ f ∈ localizationAtCenterSubalgebra w D.rescaledAffineRing, w f < 1 → ∃ (ϖ : k) (a₀ a' : Ω) (a : Fin C.r → Ω) (b : Fin C.c → Ω),
    w (algebraMap k Ω ϖ) < 1 ∧ a₀ ∈ localizationAtCenterSubalgebra w D.rescaledAffineRing ∧ a' ∈ localizationAtCenterSubalgebra w D.rescaledAffineRing ∧ (∀ i, a i ∈ localizationAtCenterSubalgebra w D.rescaledAffineRing) ∧
    (∀ j, b j ∈ localizationAtCenterSubalgebra w D.rescaledAffineRing) ∧
    f = algebraMap k Ω ϖ * a₀ + a' * D.x0' + ∑ i, a i * D.x' i + ∑ j, b j * C.y j := by
  rintro f ⟨g, hg, h, hh, h1, rfl⟩ hf
  have hgw : w g < 1 := by rwa [map_div₀, h1, div_one] at hf
  obtain ⟨g0, hg0, a0, ha0, a, ha, hgE⟩ := D.exists_affineModel_add_rescaledCoord_mul_eq hg
  have hE := D.valuation_rescaledCoord_combination_lt_one ha0 ha
  have hg0w : w g0 < 1 := by
    have e : g0 = g - (a0 * D.x0' + ∑ i, a i * D.x' i) := by rw [hgE]; ring
    rw [e]; exact (w.map_sub _ _).trans_lt (max_lt hgw hE)
  obtain ⟨ϖ, b0, b', b, c, hϖ, hb0, hb', hb, hc, hg0E⟩ := C.max_eq g0 (affineModel_le_ring C hg0) hg0w
  have hR := D.ring_le_localizationAtCenter_rescaledAffineRing
  have hhi : h⁻¹ ∈ localizationAtCenterSubalgebra w D.rescaledAffineRing := inv_mem_localizationAtCenterSubalgebra (le_localizationAtCenterSubalgebra _ hh) h1
  refine ⟨ϖ, b0 * h⁻¹, (b' * algebraMap k Ω D.γ₀ + a0) * h⁻¹,
    fun i => (b i * algebraMap k Ω (D.γ i) + a i) * h⁻¹, fun j => c j * h⁻¹, hϖ,
    mul_mem (hR hb0) hhi, mul_mem (add_mem (mul_mem (hR hb') (algebraMap_mem_of_valuation_le_one _ D.hle0)) (le_localizationAtCenterSubalgebra _ ha0)) hhi,
    fun i => mul_mem (add_mem (mul_mem (hR (hb i)) (algebraMap_mem_of_valuation_le_one _ (D.hle i))) (le_localizationAtCenterSubalgebra _ (ha i))) hhi,
    fun j => mul_mem (hR (hc j)) hhi, ?_⟩
  have e1 : ∑ i, (b i * algebraMap k Ω (D.γ i) + a i) * h⁻¹ * D.x' i =
      (∑ i, b i * C.x i + ∑ i, a i * D.x' i) * h⁻¹ := by
    rw [add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [D.heq i]; ring
  have e2 : ∑ j, c j * h⁻¹ * C.y j = (∑ j, c j * C.y j) * h⁻¹ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, div_eq_mul_inv, hgE, hg0E, D.heq0]; ring

theorem exists_polynomial_residueCoord_simple_root : ∀ f ∈ localizationAtCenterSubalgebra w D.rescaledAffineRing, ∃ G : (MvPolynomial (Fin C.s) (groundValuationRing k w))[X],
    w ((G.map (MvPolynomial.aeval C.W).toRingHom).eval f) < 1 ∧
    w ((derivative (G.map (MvPolynomial.aeval C.W).toRingHom)).eval f) = 1 := by
  rintro f ⟨g, hg, h, hh, h1, rfl⟩
  obtain ⟨g0, hg0, a0, ha0, a, ha, hgE⟩ := D.exists_affineModel_add_rescaledCoord_mul_eq hg
  obtain ⟨h0, hh0, b0, hb0, b, hb, hhE⟩ := D.exists_affineModel_add_rescaledCoord_mul_eq hh
  have hE := D.valuation_rescaledCoord_combination_lt_one ha0 ha
  have hF := D.valuation_rescaledCoord_combination_lt_one hb0 hb
  have hh0w : w h0 = 1 := by
    have e : h0 = -(b0 * D.x0' + ∑ i, b i * D.x' i) + h := by rw [hhE]; ring
    rw [e, w.map_add_eq_of_lt_right (by rwa [Valuation.map_neg, h1]), h1]
  have hhne : h ≠ 0 := by rintro rfl; simp at h1
  have hh0ne : h0 ≠ 0 := by rintro rfl; simp at hh0w
  have hf0 : g0 / h0 ∈ C.R := (ring_eq_localizationAtCenter_affineModel C).ge ⟨g0, hg0, h0, hh0, hh0w, rfl⟩
  obtain ⟨G, hG1, hG2⟩ := C.res_sep _ hf0
  have hd : w (g / h - g0 / h0) < 1 := by
    have e : g / h - g0 / h0 = ((a0 * D.x0' + ∑ i, a i * D.x' i) * h0 -
        (b0 * D.x0' + ∑ i, b i * D.x' i) * g0) / (h * h0) := by
      rw [div_sub_div _ _ hhne hh0ne, hgE, hhE]; ring
    rw [e, map_div₀, map_mul, h1, hh0w, mul_one, div_one]
    refine (w.map_sub _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul, hh0w, mul_one]; exact hE
    · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (D.valuation_le_one_of_mem_rescaledAffineRing _ (D.affineModel_le_rescaledAffineRing hg0))).trans_lt hF
  have hW : ∀ l, w (C.W l) ≤ 1 := fun l => valuation_le_one_of_mem_ring C _ (C.W_mem l)
  have hcoef : ∀ (H : (MvPolynomial (Fin C.s) (groundValuationRing k w))[X]) n,
      w ((H.map (MvPolynomial.aeval C.W).toRingHom).coeff n) ≤ 1 := fun H n => by
    rw [Polynomial.coeff_map]; exact valuation_aeval_le_one hW _
  exact ⟨G, valuation_eval_lt_one_and_derivative_eq_one_of_sub (hcoef G) (fun n => by rw [Polynomial.derivative_map]; exact hcoef _ n)
    (valuation_le_one_of_mem_localizationAtCenterSubalgebra D.valuation_le_one_of_mem_rescaledAffineRing _ ⟨g, hg, h, hh, h1, rfl⟩) (valuation_le_one_of_mem_ring C _ hf0) hd hG1 hG2⟩

theorem valuesMulIndependent_rescaledBoundaryCoord : ValuesMulIndependent k w D.x' := by
  have hv : _ ∧ _ := C.valIndep
  show _ ∧ _
  refine ⟨fun i hi => hv.1 i (by rw [D.heq i, hi, mul_zero]), fun a γ' hγ' he => hv.2 a
    (γ' * ∏ i, D.γ i ^ a i) (mul_ne_zero hγ' (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (D.hγ i))) ?_⟩
  rw [Valuation.comap_apply] at he ⊢
  rw [map_mul, map_mul, ← he, map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [D.heq i, map_mul, mul_zpow, map_zpow₀, map_zpow₀, mul_comm]

noncomputable def rescaledPi : k := C.π / (D.γ₀ * ∏ i, D.γ i)

theorem rescaledComplementCoord_mul_prod_eq_rescaledPi : D.x0' * ∏ i, D.x' i = algebraMap k Ω D.rescaledPi := by
  have hne : algebraMap k Ω D.γ₀ * ∏ i, algebraMap k Ω (D.γ i) ≠ 0 :=
    mul_ne_zero D.algebraMap_complementScale_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => D.algebraMap_boundaryScale_ne_zero i)
  rw [rescaledPi, map_div₀, map_mul, map_prod, eq_div_iff hne, ← C.prod_eq, D.heq0,
    show ∏ i, C.x i = ∏ i, (algebraMap k Ω (D.γ i) * D.x' i) from Finset.prod_congr rfl fun i _ => D.heq i,
    Finset.prod_mul_distrib]
  ring

theorem valuation_rescaledPi_lt_one : w (algebraMap k Ω D.rescaledPi) < 1 := by
  rw [← D.rescaledComplementCoord_mul_prod_eq_rescaledPi, map_mul, map_prod]
  exact (mul_le_of_le_one_right zero_le (Finset.prod_le_one₀ (fun _ _ => zero_le)
    fun i _ => (D.hlt i).le)).trans_lt D.hlt0

theorem rescaledPi_ne_zero : D.rescaledPi ≠ 0 :=
  div_ne_zero C.pi_ne (mul_ne_zero D.h0 (Finset.prod_ne_zero_iff.2 fun i _ => D.hγ i))

noncomputable def rescaledChart : ValuationChart w K where
  r := C.r
  c := C.c
  s := C.s
  π := D.rescaledPi
  x0 := D.x0'
  x := D.x'
  y := C.y
  W := C.W
  R := localizationAtCenterSubalgebra w D.rescaledAffineRing
  aff := ⟨D.rescaledAffineRing, D.isAffineModel_rescaledAffineRing, rfl⟩
  pi_ne := D.rescaledPi_ne_zero
  pi_lt := D.valuation_rescaledPi_lt_one
  prod_eq := D.rescaledComplementCoord_mul_prod_eq_rescaledPi
  x0_mem := ⟨le_localizationAtCenterSubalgebra _ D.rescaledComplementCoord_mem, D.hlt0⟩
  x_mem i := ⟨le_localizationAtCenterSubalgebra _ (D.rescaledBoundaryCoord_mem i), D.hlt i⟩
  y_mem j := ⟨D.ring_le_localizationAtCenter_rescaledAffineRing (C.y_mem j).1, (C.y_mem j).2⟩
  W_mem l := D.ring_le_localizationAtCenter_rescaledAffineRing (C.W_mem l)
  max_eq := D.exists_eq_pi_mul_add_coord_mul_of_valuation_lt_one
  valIndep := D.valuesMulIndependent_rescaledBoundaryCoord
  resIndep := C.resIndep
  res_sep := D.exists_polynomial_residueCoord_simple_root
  r_eq := C.r_eq
  s_eq := C.s_eq
  dim_eq := C.dim_eq

@[simp] theorem rescaledChart_ring : D.rescaledChart.R = localizationAtCenterSubalgebra w D.rescaledAffineRing := rfl
@[simp] theorem rescaledChart_boundaryCoord : D.rescaledChart.x = D.x' := rfl
@[simp] theorem rescaledChart_complementCoord : D.rescaledChart.x0 = D.x0' := rfl

end Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement.ChartRescaling
