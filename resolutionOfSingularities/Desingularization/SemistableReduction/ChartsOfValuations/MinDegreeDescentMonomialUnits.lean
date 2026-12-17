import Desingularization.SemistableReduction.ChartsOfValuations.MinDegreeDescentFiniteGeneration
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.MinimalDegreeDescent
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {K K' : IntermediateField k Ω} {A : Subalgebra k Ω} {G : Polynomial Ω} {θ₀ θ : Ω}

theorem zpow_mem_localRing_and_valuation_eq_one (C' : MonomialChart w K') {u : Ω} (hu : u ∈ C'.R) (h1 : w u = 1) (n : ℤ) :
    u ^ n ∈ C'.R ∧ w (u ^ n) = 1 := by
  refine ⟨?_, by rw [map_zpow₀, h1, one_zpow]⟩
  cases n with
  | ofNat n => simpa using pow_mem hu n
  | negSucc n =>
    rw [zpow_negSucc]; exact C'.inv_mem (pow_mem hu _) (by rw [map_pow, h1, one_pow])

theorem prod_zpow_mem_localRing_and_valuation_eq_one (C' : MonomialChart w K') {r : ℕ} (u : Fin r → Ω) (hu : ∀ i, u i ∈ C'.R)
    (h1 : ∀ i, w (u i) = 1) (a : Fin r → ℤ) :
    (∏ i, u i ^ a i) ∈ C'.R ∧ w (∏ i, u i ^ a i) = 1 :=
  ⟨prod_mem fun i _ => (zpow_mem_localRing_and_valuation_eq_one C' (hu i) (h1 i) (a i)).1, by
    rw [map_prod]; exact Finset.prod_eq_one fun i _ => (zpow_mem_localRing_and_valuation_eq_one C' (hu i) (h1 i) (a i)).2⟩

theorem valuation_mul_le_of_mem_localRing (C' : MonomialChart w K') {a q : Ω} (hq : q ∈ C'.R) : w (a * q) ≤ w a := by
  rw [map_mul]; exact (mul_le_mul_of_nonneg_left (C'.valuation_le_one hq) zero_le).trans (by rw [mul_one])

theorem eq_zero_of_numMonomialCoordinates_eq_zero (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (hA : AbhyankarInequality k Ω w)
    (C' : MonomialChart w K') (hr : C'.r = 0) {D : Ω} (hD : D ∈ K') (hD1 : w D < 1) : D = 0 := by
  by_contra h0
  have hw0 : w D ≠ 0 := (map_ne_zero w).2 h0
  have hv : Desingularization.MultiplicativelyIndependentValues w ![D] := by
    refine ⟨fun i => by fin_cases i; simpa using h0, fun a ha => ?_⟩
    simp only [Fin.prod_univ_one, Matrix.cons_val_fin_one] at ha
    have : a 0 = 0 := (zpow_eq_one_iff_right₀ zero_le (ne_of_lt hD1)).1 ha
    funext i; fin_cases i; exact this
  have := le_ratRank_of_valIndep hw hA C'.essFiniteType (x := ![D]) (fun i => by fin_cases i; simpa using hD) hv
  rw [← C'.r_eq, hr] at this
  omega

theorem exists_mem_localizationAtCenterSubalgebra_sub_eq_sq_mul (hH : IsHenselianRoot w A G θ₀ θ) (C' : MonomialChart w K') (hAR : A ≤ C'.R) (hθR : θ ∈ C'.R)
    {B1 : Subalgebra k Ω} (hB1R : B1 ≤ C'.R) (hRE : C'.R = localizationAtCenterSubalgebra w (B1 ⊔ Algebra.adjoin k {θ}))
    (hθ1B : newtonIterate G θ₀ 1 ∈ localizationAtCenterSubalgebra w B1) {t : Ω} (ht : t ∈ C'.R) :
    ∃ t1 ∈ localizationAtCenterSubalgebra w B1, ∃ q ∈ C'.R, t1 - t = (θ₀ - θ) ^ 2 * q := by
  have hR1 : ∀ f ∈ C'.R, w f ≤ 1 := fun f hf => C'.valuation_le_one hf
  have hA1 : ∀ f ∈ A, w f ≤ 1 := fun f hf => hR1 f (hAR hf)
  set θ₁ := newtonIterate G θ₀ 1 with hθ₁
  have hθ1R : θ₁ ∈ C'.R := hH.newtonIterate_mem hAR hR1 C'.localizationAtCenterSubalgebra_localRing 1
  obtain ⟨q1, hq1, hθ1⟩ := hH.exists_newtonIterate_sub_eq_pow_mul hAR hR1 C'.localizationAtCenterSubalgebra_localRing hθR 1
  have hθ1' : θ₁ - θ = (θ₀ - θ) ^ 2 * q1 := by rw [hθ1]; norm_num
  have hclose : w (θ₁ - θ) < 1 := valuation_newtonIterate_sub_lt_one hH hA1 1
  rw [hRE] at ht
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := mem_localizationAtCenterSubalgebra.1 ht
  obtain ⟨P, hP, rfl⟩ := mem_sup_adjoin_singleton_iff.1 hg
  obtain ⟨Q, hQ, rfl⟩ := mem_sup_adjoin_singleton_iff.1 hh
  have hPc : ∀ i, P.coeff i ∈ localizationAtCenterSubalgebra w B1 := fun i => le_localizationAtCenterSubalgebra _ (hP i)
  have hQc : ∀ i, Q.coeff i ∈ localizationAtCenterSubalgebra w B1 := fun i => le_localizationAtCenterSubalgebra _ (hQ i)
  have hPB : P.eval θ₁ ∈ localizationAtCenterSubalgebra w B1 := eval_mem hPc hθ1B
  have hQB : Q.eval θ₁ ∈ localizationAtCenterSubalgebra w B1 := eval_mem hQc hθ1B
  obtain ⟨qP, hqP, eP⟩ := exists_eval_sub_eq_mul (fun i => hB1R (hP i)) hθ1R hθR
  obtain ⟨qQ, hqQ, eQ⟩ := exists_eval_sub_eq_mul (fun i => hB1R (hQ i)) hθ1R hθR
  have hQ1 : w (Q.eval θ₁) = 1 := valuation_eq_one_of_sub_lt_one hh1 (by
    rw [eQ]; exact lt_of_le_of_lt (valuation_mul_le_of_mem_localRing C' hqQ) hclose)
  have hQ0 : Q.eval θ ≠ 0 := by intro h; rw [h, map_zero] at hh1; exact zero_ne_one hh1
  have hQEvalNe : Q.eval θ₁ ≠ 0 := by intro h; rw [h, map_zero] at hQ1; exact zero_ne_one hQ1
  have hQR : Q.eval θ ∈ C'.R := eval_mem (fun i => hB1R (hQ i)) hθR
  have hPR : P.eval θ ∈ C'.R := eval_mem (fun i => hB1R (hP i)) hθR
  have hQ1R : Q.eval θ₁ ∈ C'.R := eval_mem (fun i => hB1R (hQ i)) hθ1R
  refine ⟨P.eval θ₁ / Q.eval θ₁, ?_, q1 * (qP * Q.eval θ - P.eval θ * qQ) * ((Q.eval θ₁)⁻¹ * (Q.eval θ)⁻¹),
    ?_, ?_⟩
  · rw [← localizationAtCenterSubalgebra_idem B1]; exact ⟨_, hPB, _, hQB, hQ1, rfl⟩
  · exact mul_mem (mul_mem hq1 (sub_mem (mul_mem hqP hQR) (mul_mem hPR hqQ)))
      (mul_mem (C'.inv_mem hQ1R hQ1) (C'.inv_mem hQR hh1))
  · have key : P.eval θ₁ * Q.eval θ - Q.eval θ₁ * P.eval θ =
        (θ₀ - θ) ^ 2 * (q1 * (qP * Q.eval θ - P.eval θ * qQ)) := by
      linear_combination Q.eval θ * eP - P.eval θ * eQ + (qP * Q.eval θ - P.eval θ * qQ) * hθ1'
    rw [div_sub_div _ _ hQEvalNe hQ0, key]
    field_simp

end Desingularization.SemistableReduction.Charts.MinimalDegreeDescent
