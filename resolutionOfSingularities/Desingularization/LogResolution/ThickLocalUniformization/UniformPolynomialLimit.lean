import Desingularization.LogResolution.ThickLocalUniformization.GaussBound
open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.GaussBounds
open Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds

variable {K : Type u} [Field K] {v : Valuation K ℝ≥0} {F : Type u} [NormedField F] [IsUltrametricDist F] {e : ℕ}
  {act : (K →+* F) → (Fin e → F) → (K →+* F)}

theorem norm_sub_le_of_norm_le {x y : F} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact norm_add_le_of_norm_le hx (by rwa [norm_neg])

theorem exists_norm_act_sub_le_mul_of_isUniformlyGradedTrivial {f : K} (h : IsUniformlyGradedTrivial v act f) : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ P s, IsIsometricPolydiscPoint v P s → ‖act P s f - P f‖ ≤ θ * v f := by
  obtain ⟨θ, h1, h2⟩ := h
  exact ⟨max θ 0, le_max_right _ _, max_lt h1 one_pos, fun P s g =>
    (h2 P s g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (v f).2)⟩

theorem norm_act_eq_of_isUniformlyGradedTrivial {f : K} (h : IsUniformlyGradedTrivial v act f) {P s} (g : IsIsometricPolydiscPoint v P s) : ‖act P s f‖ = v f := by
  obtain ⟨θ, h0, h1, h2⟩ := exists_norm_act_sub_le_mul_of_isUniformlyGradedTrivial h
  by_cases hf : f = 0
  · simp [hf]
  have hv : (0 : ℝ) < v f := by exact_mod_cast (Valuation.pos_iff v).2 hf
  have hlt : ‖act P s f - P f‖ < ‖P f‖ := by rw [g.1]; exact (h2 P s g).trans_lt (by nlinarith)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
  rw [sub_add_cancel, max_eq_right hlt.le, g.1] at this
  exact this

theorem isUniformlyGradedTrivial_mul {a b : K} (ha : IsUniformlyGradedTrivial v act a) (hb : IsUniformlyGradedTrivial v act b) : IsUniformlyGradedTrivial v act (a * b) := by
  obtain ⟨θ, h0, h1, h2⟩ := exists_norm_act_sub_le_mul_of_isUniformlyGradedTrivial ha
  obtain ⟨θ', h0', h1', h2'⟩ := exists_norm_act_sub_le_mul_of_isUniformlyGradedTrivial hb
  refine ⟨max θ θ', max_lt h1 h1', fun P s g => ?_⟩
  have e1 : act P s (a * b) - P (a * b) = (act P s a - P a) * act P s b + P a * (act P s b - P b) := by
    simp only [map_mul]; ring
  have ha0 : (0 : ℝ) ≤ v a := (v a).2
  have hb0 : (0 : ℝ) ≤ v b := (v b).2
  rw [e1, map_mul, NNReal.coe_mul]
  refine norm_add_le_of_norm_le ((norm_mul_le_mul_of_norm_le (h2 P s g) (norm_act_eq_of_isUniformlyGradedTrivial hb g).le).trans ?_) ((norm_mul_le_mul_of_norm_le (g.1 a).le (h2' P s g)).trans ?_)
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg ha0 hb0)
  · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg ha0 hb0)

theorem isUniformlyGradedTrivial_inv {b : K} (hb : IsUniformlyGradedTrivial v act b) : IsUniformlyGradedTrivial v act b⁻¹ := by
  obtain ⟨θ, h0, h1, h2⟩ := exists_norm_act_sub_le_mul_of_isUniformlyGradedTrivial hb
  refine ⟨θ, h1, fun P s g => ?_⟩
  by_cases hf : b = 0
  · simp [hf]
  have hv : (0 : ℝ) < v b := by exact_mod_cast (Valuation.pos_iff v).2 hf
  have n1 : act P s b ≠ 0 := (map_ne_zero _).2 hf
  have n2 : P b ≠ 0 := (map_ne_zero _).2 hf
  have e1 : act P s b⁻¹ - P b⁻¹ = -(act P s b - P b) / (act P s b * P b) := by
    simp only [map_inv₀]; field_simp; ring
  rw [e1, norm_div, norm_neg, norm_mul, norm_act_eq_of_isUniformlyGradedTrivial hb g, g.1, map_inv₀, NNReal.coe_inv, div_le_iff₀ (by positivity)]
  refine (h2 P s g).trans (le_of_eq ?_)
  field_simp

theorem isUniformPolynomialLimit_mul {a b : K} (ha : IsUniformPolynomialLimit v act a) (hb : IsUniformPolynomialLimit v act b) (ga : IsUniformlyGradedTrivial v act a) (gb : IsUniformlyGradedTrivial v act b) :
    IsUniformPolynomialLimit v act (a * b) := by
  intro ε hε
  have ha0 : (0 : ℝ) ≤ v a := (v a).2
  have hb0 : (0 : ℝ) ≤ v b := (v b).2
  obtain ⟨qa, hqa⟩ := ha (min 1 (ε / (v b + 1))) (by positivity)
  obtain ⟨qb, hqb⟩ := hb (ε / (v a + 1)) (by positivity)
  refine ⟨qa * qb, fun P s g => ?_⟩
  have e1 : act P s (a * b) - eval₂ P s (qa * qb) =
      (act P s a - eval₂ P s qa) * act P s b + eval₂ P s qa * (act P s b - eval₂ P s qb) := by
    simp only [map_mul, eval₂_mul]; ring
  have hq : ‖eval₂ P s qa‖ ≤ v a + 1 := by
    have : eval₂ P s qa = act P s a - (act P s a - eval₂ P s qa) := by ring
    rw [this]
    exact norm_sub_le_of_norm_le (by rw [norm_act_eq_of_isUniformlyGradedTrivial ga g]; linarith) ((hqa P s g).trans ((min_le_left _ _).trans (by linarith)))
  rw [e1]
  refine norm_add_le_of_norm_le ((norm_mul_le_mul_of_norm_le ((hqa P s g).trans (min_le_right _ _)) (norm_act_eq_of_isUniformlyGradedTrivial gb g).le).trans ?_)
    ((norm_mul_le_mul_of_norm_le hq (hqb P s g)).trans (le_of_eq (by field_simp)))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

theorem isUniformPolynomialLimit_inv {b : K} (hb : IsUniformPolynomialLimit v act b) (gb : IsUniformlyGradedTrivial v act b) : IsUniformPolynomialLimit v act b⁻¹ := by
  intro ε hε
  by_cases hf : b = 0
  · exact ⟨0, fun P s _ => by simp [hf, hε.le]⟩
  obtain ⟨θ, h0, h1, h2⟩ := exists_norm_act_sub_le_mul_of_isUniformlyGradedTrivial gb
  have hv : (0 : ℝ) < v b := by exact_mod_cast (Valuation.pos_iff v).2 hf
  set δ : ℝ := min (1 / 2) (ε * v b) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨q, hq⟩ := hb (δ * v b) (by positivity)
  have ht1 : max θ δ < 1 := max_lt h1 ((min_le_left _ _).trans_lt (by norm_num))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ0 ht1
  refine ⟨C b⁻¹ * ∑ i ∈ Finset.range n, (1 - q * C b⁻¹) ^ i, fun P s g => ?_⟩
  have n1 : act P s b ≠ 0 := (map_ne_zero _).2 hf
  have n2 : P b ≠ 0 := (map_ne_zero _).2 hf
  set x := act P s b / P b with hx
  set u := 1 - eval₂ P s q * (P b)⁻¹ with hu
  set S := ∑ i ∈ Finset.range n, u ^ i with hS
  have hev : eval₂ P s (C b⁻¹ * ∑ i ∈ Finset.range n, (1 - q * C b⁻¹) ^ i) = (P b)⁻¹ * S := by
    rw [← coe_eval₂Hom]; simp [hS, hu, map_sum]
  have hdiv : ∀ {z : F} {r : ℝ}, ‖z‖ ≤ r * v b → ‖z / P b‖ ≤ r := fun {z r} hz => by
    rw [norm_div, g.1, div_le_iff₀ hv]; exact hz
  have a1 : ‖(1 - u) - x‖ ≤ δ := by
    have : (1 - u) - x = -(act P s b - eval₂ P s q) / P b := by rw [hu, hx]; field_simp; ring
    rw [this]; exact hdiv (by rw [norm_neg]; exact hq P s g)
  have a2 : ‖u‖ ≤ max θ δ := by
    have : u = -((act P s b - P b) / P b) - ((1 - u) - x) := by rw [hx]; field_simp; ring
    rw [this]
    exact norm_sub_le_of_norm_le (by rw [norm_neg]; exact (hdiv (h2 P s g)).trans (le_max_left _ _)) (a1.trans (le_max_right _ _))
  have a3 : ‖S‖ ≤ 1 := norm_sum_le_of_forall_norm_le _ _ zero_le_one fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (a2.trans ht1.le)
  have a4 : S * (1 - u) = 1 - u ^ n := by rw [hS]; exact geom_sum_mul_neg u n
  have e1 : act P s b⁻¹ - (P b)⁻¹ * S = (u ^ n + ((1 - u) - x) * S) / act P s b := by
    have : u ^ n = 1 - S * (1 - u) := by rw [a4]; ring
    rw [this, map_inv₀, hx]; field_simp; ring
  rw [hev, e1, norm_div, norm_act_eq_of_isUniformlyGradedTrivial gb g, div_le_iff₀ hv]
  refine le_trans (norm_add_le_of_norm_le (r := δ) ?_ ?_) (min_le_right _ _)
  · rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) a2 n).trans hn.le
  · simpa using norm_mul_le_mul_of_norm_le a1 a3

theorem isUniformPolynomialLimit_and_isUniformlyGradedTrivial_of_subring (R : Subring K) (hR : ∀ f : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ f = a / b)
    (h1 : ∀ f ∈ R, IsUniformPolynomialLimit v act f) (h2 : ∀ f ∈ R, IsUniformlyGradedTrivial v act f) (f : K) : IsUniformPolynomialLimit v act f ∧ IsUniformlyGradedTrivial v act f := by
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hR f
  rw [div_eq_mul_inv]
  exact ⟨isUniformPolynomialLimit_mul (h1 a ha) (isUniformPolynomialLimit_inv (h1 b hb) (h2 b hb)) (h2 a ha) (isUniformlyGradedTrivial_inv (h2 b hb)),
    isUniformlyGradedTrivial_mul (h2 a ha) (isUniformlyGradedTrivial_inv (h2 b hb))⟩

end Desingularization.LogResolution.ThickLocalUniformization.GaussBounds
