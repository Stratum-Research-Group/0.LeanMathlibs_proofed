import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MinDegreeDescentResidue
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartStandardPresentationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MinimalDegreeDescent
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {K K' : IntermediateField k Ω} {A : Subalgebra (groundValuationRing k w) Ω} {G : Polynomial Ω} {θ₀ θ : Ω}

theorem le_ring_and_mem_ring_of_isHenselRoot (hH : IsHenselRoot w A G θ₀ θ) (C' : ValuationChart w K')
    (hDen : C'.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin (groundValuationRing k w) {θ})) (hIF : C'.IsGroundMaximalIdealMultiple (G.eval θ₀)) :
    A ≤ C'.R ∧ θ ∈ C'.R ∧ (∃ ϖ : k, ϖ ≠ 0 ∧ w (algebraMap k Ω ϖ) < 1 ∧ (θ₀ - θ) / algebraMap k Ω ϖ ∈ C'.R) ∧
      w (θ₀ - θ) < 1 := by
  have hAR : A ≤ C'.R := le_sup_left.trans hDen.1
  have hθR : θ ∈ C'.R := hDen.1 ((le_sup_right : Algebra.adjoin (groundValuationRing k w) {θ} ≤ A ⊔ _)
    (Algebra.subset_adjoin rfl))
  have hδ1 : w (θ₀ - θ) < 1 := by rw [Valuation.map_sub_swap]; exact hH.2.2.2.2.2
  refine ⟨hAR, hθR, ?_, hδ1⟩
  obtain ⟨e, he, he1, hGe⟩ := hH.exists_eval_eq_sub_mul_unit hAR (fun f hf => C'.valuation_le_one hf) hθR (hAR hH.2.2.1)
    hδ1
  have hne : e ≠ 0 := by intro h; rw [h, map_zero] at he1; exact zero_ne_one he1
  obtain ⟨ϖ, hϖ0, hϖ1, g, hg, hGg⟩ : ∃ ϖ : k, ϖ ≠ 0 ∧ w (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ C'.R,
      G.eval θ₀ = algebraMap k Ω ϖ * g := by
    obtain ⟨ϖ, hϖ1, g, hg, hGg⟩ := hIF
    by_cases h0 : ϖ = 0
    · exact ⟨C'.π, C'.pi_ne, C'.pi_lt, 0, zero_mem _, by rw [hGg, h0]; simp⟩
    · exact ⟨ϖ, h0, hϖ1, g, hg, hGg⟩
  have hϖ : algebraMap k Ω ϖ ≠ 0 := by simpa using hϖ0
  refine ⟨ϖ, hϖ0, hϖ1, ?_⟩
  have : (θ₀ - θ) / algebraMap k Ω ϖ = g * e⁻¹ := by
    have h2 : θ₀ - θ = G.eval θ₀ * e⁻¹ := by rw [hGe]; field_simp
    rw [h2, hGg]; field_simp
  rw [this]
  exact mul_mem hg (C'.inv_mem_of_valuation_eq_one he he1)

theorem valuation_newtonIterate_sub_lt_one (hH : IsHenselRoot w A G θ₀ θ) (hA1 : ∀ f ∈ A, w f ≤ 1) (j : ℕ) :
    w (newtonIterate G θ₀ j - θ) < 1 := by
  have h1 : w (θ₀ - θ) < 1 := by rw [Valuation.map_sub_swap]; exact hH.2.2.2.2.2
  exact lt_of_le_of_lt (hH.valuation_newtonIterate_sub_le hA1 j).1 (pow_lt_one₀ zero_le h1 (by positivity))

theorem exists_eq_eval_div_eval_of_mem_ring (hM : MonomialProperties k Ω w) (hH : IsHenselRoot w A G θ₀ θ) (C' : ValuationChart w K')
    (hDen : C'.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin (groundValuationRing k w) {θ})) (hIF : C'.IsGroundMaximalIdealMultiple (G.eval θ₀))
    {g : Ω} (hg : g ∈ C'.R) :
    ∃ (a b : Polynomial Ω) (j : ℕ), (∀ i, a.coeff i ∈ A) ∧ (∀ i, b.coeff i ∈ A) ∧
      g = a.eval θ / b.eval θ ∧ w (b.eval θ / b.eval (newtonIterate G θ₀ j)) = 1 ∧
      C'.IsMonomial (b.eval (newtonIterate G θ₀ j)) ∧
      a.eval (newtonIterate G θ₀ j) / b.eval (newtonIterate G θ₀ j) ∈ C'.R ∧
      G.eval (newtonIterate G θ₀ j) / b.eval (newtonIterate G θ₀ j) ^ 2 ∈ C'.R := by
  obtain ⟨hAR, hθR, ⟨ϖ, hϖ0, hϖ1, hδx⟩, hδ1⟩ := le_ring_and_mem_ring_of_isHenselRoot hH C' hDen hIF
  have hR1 : ∀ f ∈ C'.R, w f ≤ 1 := fun f hf => C'.valuation_le_one hf
  obtain ⟨bb, hbbA, hbm, hgbA⟩ := hDen.2 g hg
  obtain ⟨b, hb, rfl⟩ := mem_sup_adjoin_singleton_iff.1 hbbA
  obtain ⟨a, ha, hab⟩ := mem_sup_adjoin_singleton_iff.1 hgbA
  have hb0 : b.eval θ ≠ 0 := hbm.ne_zero
  have hbR : b.eval θ ∈ C'.R := hDen.1 hbbA
  obtain ⟨N, g', hg', hN'⟩ := (hM K' C').1 _ hbm ϖ hϖ0 hϖ1
  have hN : algebraMap k Ω ϖ ^ N / b.eval θ ∈ C'.R := by
    rw [hN']; exact mul_mem (ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one C'.R hϖ1.le) hg'
  set D := θ₀ - θ with hD
  have hx0 : algebraMap k Ω ϖ ≠ 0 := by simpa using hϖ0
  have hDN : D ^ N / b.eval θ ∈ C'.R := by
    have : D ^ N / b.eval θ = (D / algebraMap k Ω ϖ) ^ N * (algebraMap k Ω ϖ ^ N / b.eval θ) := by
      rw [div_pow]; field_simp
    rw [this]; exact mul_mem (pow_mem hδx N) hN
  obtain ⟨e, he⟩ : ∃ e, 2 ^ (2 * N + 1) = 2 * N + 1 + e :=
    Nat.exists_eq_add_of_le (Nat.lt_two_pow_self).le
  set j := 2 * N + 1 with hj
  set θj := newtonIterate G θ₀ j with hθjdef
  have hθjR : θj ∈ C'.R := hH.newtonIterate_mem hAR hR1 C'.centerSubalgebra_ring j
  obtain ⟨q, hq, hθjq⟩ := hH.exists_newtonIterate_sub_eq_pow_mul hAR hR1 C'.centerSubalgebra_ring hθR j
  have hθj' : θj - θ = D ^ N * D ^ N * (D * D ^ e * q) := by
    rw [hθjq, he, ← hD]; ring
  have hcR : ∀ (p : Polynomial Ω), (∀ i, p.coeff i ∈ A) → ∀ i, p.coeff i ∈ C'.R :=
    fun p hp i => hAR (hp i)
  obtain ⟨qb, hqb, hbq⟩ := exists_eval_sub_eq_mul (hcR b hb) hθjR hθR
  obtain ⟨qa, hqa, haq⟩ := exists_eval_sub_eq_mul (hcR a ha) hθjR hθR
  have hDR : D ∈ C'.R := sub_mem (hAR hH.2.2.1) hθR
  set s := D ^ N / b.eval θ * (D ^ N * D ^ e * q * qb) with hsdef
  have hs : s ∈ C'.R :=
    mul_mem hDN (mul_mem (mul_mem (mul_mem (pow_mem hDR N) (pow_mem hDR e)) hq) hqb)
  have hm : (b.eval θj - b.eval θ) / b.eval θ = D * s := by
    rw [hbq, hθj', hsdef]; (field_simp; try ring)
  have hmR : D * s ∈ C'.R := mul_mem hDR hs
  have hm1 : w (D * s) < 1 := by
    rw [map_mul]
    calc w D * w s ≤ w D * 1 := mul_le_mul_of_nonneg_left (hR1 s hs) zero_le
      _ < 1 := by rw [mul_one]; exact hδ1
  set v := b.eval θj / b.eval θ with hvdef
  have hv : v = 1 + D * s := by rw [← hm, hvdef]; (field_simp; try ring)
  have hv1 : w v = 1 := eq_one_of_valuation_sub_lt_one (x := 1) (map_one w) (by rw [hv, add_sub_cancel_left]; exact hm1)
  have hvR : v ∈ C'.R := hv ▸ add_mem (one_mem _) hmR
  have hv0 : v ≠ 0 := by intro h; rw [h, map_zero] at hv1; exact zero_ne_one hv1
  have hbj : b.eval θj = b.eval θ * v := by rw [hvdef]; field_simp
  have hvi : v⁻¹ ∈ C'.R := C'.inv_mem_of_valuation_eq_one hvR hv1
  have hgR : g ∈ C'.R := hg
  obtain ⟨eG, heG, heG1, hGj⟩ := hH.exists_eval_eq_sub_mul_unit hAR hR1 hθR hθjR (valuation_newtonIterate_sub_lt_one hH (fun f hf => hR1 f (hAR hf)) j)
  refine ⟨a, b, j, ha, hb, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hab]; field_simp
  · have : b.eval θ / b.eval θj = v⁻¹ := by rw [hbj]; field_simp
    rw [this, map_inv₀, hv1, inv_one]
  · refine hbm.of_valuation_sub_div_lt_one ?_ ?_
    · rw [hm]; exact hmR
    · rw [hm]; exact hm1
  · have haj : a.eval θj = a.eval θ + (θj - θ) * qa := by linear_combination haq
    have : a.eval θj / b.eval θj =
        g * v⁻¹ + D ^ N / b.eval θ * (D ^ N * (D * D ^ e * q) * qa) * v⁻¹ := by
      rw [haj, hbj, hθj', ← hab]; (field_simp; try ring)
    rw [this]
    exact add_mem (mul_mem hgR hvi) (mul_mem (mul_mem hDN (mul_mem (mul_mem (pow_mem hDR N)
      (mul_mem (mul_mem hDR (pow_mem hDR e)) hq)) hqa)) hvi)
  · have : G.eval θj / b.eval θj ^ 2 =
        (D ^ N / b.eval θ) ^ 2 * (D * D ^ e * q * eG) * v⁻¹ ^ 2 := by
      rw [hGj, hbj, hθj']; (field_simp; try ring)
    rw [this]
    exact mul_mem (mul_mem (pow_mem hDN 2) (mul_mem (mul_mem (mul_mem hDR (pow_mem hDR e)) hq) heG))
      (pow_mem hvi 2)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MinimalDegreeDescent
