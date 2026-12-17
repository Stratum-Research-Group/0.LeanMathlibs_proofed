import Desingularization.SemistableReduction.ChartsOfValuations.MinDegreeDescentNearRoot
import Desingularization.SemistableReduction.ChartsOfValuations.ChartExistenceProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.MinimalDegreeDescent
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {K K' : IntermediateField k Ω} {A : Subalgebra k Ω} {G : Polynomial Ω} {θ₀ θ : Ω}

theorem le_localRing_and_root_mem_of_isHenselianRoot (hH : IsHenselianRoot w A G θ₀ θ) (C' : MonomialChart w K')
    (hDen : C'.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k {θ})) (hIF : C'.IsMultipleOfFullMonomial (G.eval θ₀)) :
    A ≤ C'.R ∧ θ ∈ C'.R ∧ (θ₀ - θ) / ∏ i, C'.x i ∈ C'.R ∧ w (θ₀ - θ) < 1 := by
  have hAR : A ≤ C'.R := le_sup_left.trans hDen.1
  have hθR : θ ∈ C'.R := hDen.1 ((le_sup_right : Algebra.adjoin k {θ} ≤ A ⊔ _)
    (Algebra.subset_adjoin rfl))
  have hδ1 : w (θ₀ - θ) < 1 := by rw [Valuation.map_sub_swap]; exact hH.2.2.2.2.2
  refine ⟨hAR, hθR, ?_, hδ1⟩
  obtain ⟨e, he, he1, hGe⟩ := hH.exists_unit_eval_eq_sub_mul hAR (fun f hf => C'.valuation_le_one hf) hθR (hAR hH.2.2.1)
    hδ1
  have hne : e ≠ 0 := by intro h; rw [h, map_zero] at he1; exact zero_ne_one he1
  have : (θ₀ - θ) / ∏ i, C'.x i = G.eval θ₀ / (∏ i, C'.x i) * e⁻¹ := by
    rw [hGe]; field_simp
  rw [this]
  exact mul_mem hIF (C'.inv_mem he he1)

theorem valuation_newtonIterate_sub_lt_one (hH : IsHenselianRoot w A G θ₀ θ) (hA1 : ∀ f ∈ A, w f ≤ 1) (j : ℕ) :
    w (newtonIterate G θ₀ j - θ) < 1 := by
  have h1 : w (θ₀ - θ) < 1 := by rw [Valuation.map_sub_swap]; exact hH.2.2.2.2.2
  exact lt_of_le_of_lt (hH.valuation_newtonIterate_sub_le hA1 j).1 (pow_lt_one₀ zero_le h1 (by positivity))

theorem exists_div_eval_newtonIterate_mem_localRing (hM : ChartMonomialProperties k Ω w) (hH : IsHenselianRoot w A G θ₀ θ) (C' : MonomialChart w K')
    (hDen : C'.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k {θ})) (hIF : C'.IsMultipleOfFullMonomial (G.eval θ₀))
    {g : Ω} (hg : g ∈ C'.R) :
    ∃ (a b : Polynomial Ω) (j : ℕ), (∀ i, a.coeff i ∈ A) ∧ (∀ i, b.coeff i ∈ A) ∧
      g = a.eval θ / b.eval θ ∧ w (b.eval θ / b.eval (newtonIterate G θ₀ j)) = 1 ∧
      C'.IsMonomial (b.eval (newtonIterate G θ₀ j)) ∧
      a.eval (newtonIterate G θ₀ j) / b.eval (newtonIterate G θ₀ j) ∈ C'.R ∧
      G.eval (newtonIterate G θ₀ j) / b.eval (newtonIterate G θ₀ j) ^ 2 ∈ C'.R := by
  obtain ⟨hAR, hθR, hδx, hδ1⟩ := le_localRing_and_root_mem_of_isHenselianRoot hH C' hDen hIF
  have hR1 : ∀ f ∈ C'.R, w f ≤ 1 := fun f hf => C'.valuation_le_one hf
  obtain ⟨bb, hbbA, hbm, hgbA⟩ := hDen.2 g hg
  obtain ⟨b, hb, rfl⟩ := mem_sup_adjoin_singleton_iff.1 hbbA
  obtain ⟨a, ha, hab⟩ := mem_sup_adjoin_singleton_iff.1 hgbA
  have hb0 : b.eval θ ≠ 0 := hbm.ne_zero
  have hbR : b.eval θ ∈ C'.R := hDen.1 hbbA
  obtain ⟨N, hN⟩ := (hM K' C').2.2.1 _ hbR hbm
  set D := θ₀ - θ with hD
  have hx0 : (∏ i, C'.x i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C'.monomialCoordinates_ne_zero i
  have hDN : D ^ N / b.eval θ ∈ C'.R := by
    have : D ^ N / b.eval θ = (D / ∏ i, C'.x i) ^ N * ((∏ i, C'.x i) ^ N / b.eval θ) := by
      rw [div_pow]; field_simp
    rw [this]; exact mul_mem (pow_mem hδx N) hN
  obtain ⟨e, he⟩ : ∃ e, 2 ^ (2 * N + 1) = 2 * N + 1 + e :=
    Nat.exists_eq_add_of_le (Nat.lt_two_pow_self).le
  set j := 2 * N + 1 with hj
  set θj := newtonIterate G θ₀ j with hθjdef
  have hθjR : θj ∈ C'.R := hH.newtonIterate_mem hAR hR1 C'.localizationAtCenterSubalgebra_localRing j
  obtain ⟨q, hq, hθjq⟩ := hH.exists_newtonIterate_sub_eq_pow_mul hAR hR1 C'.localizationAtCenterSubalgebra_localRing hθR j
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
  have hv1 : w v = 1 :=
    valuation_eq_one_of_sub_lt_one (x := 1) (map_one w) (by rw [hv, add_sub_cancel_left]; exact hm1)
  have hvR : v ∈ C'.R := hv ▸ add_mem (one_mem _) hmR
  have hv0 : v ≠ 0 := by intro h; rw [h, map_zero] at hv1; exact zero_ne_one hv1
  have hbj : b.eval θj = b.eval θ * v := by rw [hvdef]; field_simp
  have hvi : v⁻¹ ∈ C'.R := C'.inv_mem hvR hv1
  have hgR : g ∈ C'.R := hg
  obtain ⟨eG, heG, heG1, hGj⟩ :=
    hH.exists_unit_eval_eq_sub_mul hAR hR1 hθR hθjR (valuation_newtonIterate_sub_lt_one hH (fun f hf => hR1 f (hAR hf)) j)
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
    exact mul_mem (mul_mem (pow_mem hDN 2)
      (mul_mem (mul_mem (mul_mem hDR (pow_mem hDR e)) hq) heG)) (pow_mem hvi 2)

end Desingularization.SemistableReduction.Charts.MinimalDegreeDescent
