import Desingularization.SemistableReduction.StableCharts.ToricRefinementStability
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.LocalMonomialization.IntegerSubalgebra
namespace ApproximableElements
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def IsApproximable (w : Valuation Ω ℝ≥0) (L : Set Ω) (y : Ω) : Prop := ∀ ε : ℝ≥0, 0 < ε → ∃ x ∈ L, w (y - x) < ε

variable {L : IntermediateField k Ω}

theorem isApproximable_of_mem {y : Ω} (hy : y ∈ L) : IsApproximable w L y := fun ε hε => ⟨y, hy, by simpa using hε⟩

theorem isApproximable_add {y y' : Ω} (hy : IsApproximable w L y) (hy' : IsApproximable w L y') : IsApproximable w L (y + y') := by
  intro ε hε
  obtain ⟨x, hx, h⟩ := hy ε hε
  obtain ⟨x', hx', h'⟩ := hy' ε hε
  refine ⟨x + x', add_mem hx hx', ?_⟩
  rw [show y + y' - (x + x') = (y - x) + (y' - x') by ring]
  exact Valuation.map_add_lt _ h h'

theorem isApproximable_mul {y y' : Ω} (hy : IsApproximable w L y) (hy' : IsApproximable w L y') : IsApproximable w L (y * y') := by
  intro ε hε
  set A : ℝ≥0 := max (w y) (w y') + 1 with hA
  have hA1 : 1 ≤ A := le_add_of_nonneg_left bot_le
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA1
  set δ : ℝ≥0 := min 1 (ε / A) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε hA0)
  obtain ⟨x, hx, h⟩ := hy δ hδ0
  obtain ⟨x', hx', h'⟩ := hy' δ hδ0
  refine ⟨x * x', mul_mem hx hx', ?_⟩
  have hyA : w y < A := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hyA' : w y' < A := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hδε : A * δ ≤ ε := by
    calc A * δ ≤ A * (ε / A) := mul_le_mul_of_nonneg_left (min_le_right _ _) bot_le
      _ = ε := mul_div_cancel₀ _ hA0.ne'
  have e1 : w (y * (y' - x')) < ε := by
    rw [map_mul]
    calc w y * w (y' - x') ≤ A * w (y' - x') := mul_le_mul_of_nonneg_right hyA.le bot_le
      _ < A * δ := mul_lt_mul_of_pos_left h' hA0
      _ ≤ ε := hδε
  have e2 : w ((y - x) * y') < ε := by
    rw [map_mul]
    calc w (y - x) * w y' ≤ w (y - x) * A := mul_le_mul_of_nonneg_left hyA'.le bot_le
      _ = A * w (y - x) := mul_comm _ _
      _ < A * δ := mul_lt_mul_of_pos_left h hA0
      _ ≤ ε := hδε
  have e3 : w (-((y - x) * (y' - x'))) < ε := by
    rw [Valuation.map_neg, map_mul]
    calc w (y - x) * w (y' - x') < δ * δ := mul_lt_mul'' h h' bot_le bot_le
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (min_le_left _ _) bot_le
      _ = δ := one_mul _
      _ ≤ A * δ := le_mul_of_one_le_left bot_le hA1
      _ ≤ ε := hδε
  rw [show y * y' - x * x' = y * (y' - x') + (y - x) * y' + -((y - x) * (y' - x')) by ring]
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ e1 e2) e3

theorem isApproximable_inv {y : Ω} (hy : IsApproximable w L y) : IsApproximable w L y⁻¹ := by
  intro ε hε
  by_cases hy0 : y = 0
  · exact ⟨0, L.zero_mem, by simpa [hy0] using hε⟩
  have hw0 : 0 < w y := by
    rw [pos_iff_ne_zero]; exact (map_ne_zero w).2 hy0
  set δ : ℝ≥0 := min (w y) (ε * (w y * w y)) with hδ
  have hδ0 : 0 < δ := lt_min hw0 (mul_pos hε (mul_pos hw0 hw0))
  obtain ⟨x, hx, h⟩ := hy δ hδ0
  have hxy : w x = w y := by
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [← Valuation.map_neg, neg_sub]; exact lt_of_lt_of_le h (min_le_left _ _)
  have hx0 : x ≠ 0 := by
    intro hx0; rw [hx0, map_zero] at hxy; exact hw0.ne' hxy.symm
  refine ⟨x⁻¹, inv_mem hx, ?_⟩
  rw [show y⁻¹ - x⁻¹ = (x - y) / (x * y) by field_simp, map_div₀, map_mul, hxy,
    ← Valuation.map_neg, neg_sub]
  rw [div_lt_iff₀ (mul_pos hw0 hw0)]
  exact lt_of_lt_of_le h (min_le_right _ _)

def limitField (w : Valuation Ω ℝ≥0) (L : IntermediateField k Ω) : IntermediateField k Ω where
  carrier := {y | IsApproximable w L y}
  mul_mem' := fun ha hb => isApproximable_mul ha hb
  one_mem' := isApproximable_of_mem L.one_mem
  add_mem' := fun ha hb => isApproximable_add ha hb
  zero_mem' := isApproximable_of_mem L.zero_mem
  algebraMap_mem' c := isApproximable_of_mem (L.algebraMap_mem c)
  inv_mem' _ ha := isApproximable_inv ha

theorem le_limitField : L ≤ limitField w L := fun _ hy => isApproximable_of_mem hy

theorem isGaussVariable_of_le_limitField {F : IntermediateField k Ω} (hF : F ≤ limitField w L) {t : Ω}
    (ht : IsGaussVariable w L t) (ht1 : w t = 1) : IsGaussVariable w F t := by
  classical
  refine ⟨ht.1, fun G hG i => ?_⟩
  rw [ht1, one_pow, mul_one]
  set μ := w (G.coeff i) with hμ
  rcases eq_or_ne μ 0 with h0 | h0
  · rw [h0]; exact bot_le
  have hμ0 : 0 < μ := pos_iff_ne_zero.2 h0
  have hA : ∀ j, ∃ x ∈ L, w (G.coeff j - x) < μ := fun j => hF (hG j) μ hμ0
  choose x hxL hx using hA
  set n := G.natDegree
  have hin : i ≤ n := by
    by_contra hc; push Not at hc
    exact h0 (by rw [hμ, G.coeff_eq_zero_of_natDegree_lt hc, map_zero])
  set H : Polynomial Ω := ∑ j ∈ Finset.range (n + 1), monomial j (x j) with hH
  have hHc : ∀ j, H.coeff j = if j ∈ Finset.range (n + 1) then x j else 0 := by
    intro j; rw [hH, finsetSum_coeff]; simp only [Polynomial.coeff_monomial_apply]; rw [Finset.sum_ite_eq']
  have hCoeffMem : ∀ j, H.coeff j ∈ L := by
    intro j; rw [hHc]; split_ifs
    · exact hxL j
    · exact L.zero_mem
  have hHi : H.coeff i = x i := by
    rw [hHc, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le hin))]
  have hG1 := ht.2 H hCoeffMem i
  rw [hHi, ht1, one_pow, mul_one] at hG1
  have hxi : w (x i) = μ := by
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [Valuation.map_sub_swap]; exact hx i
  have hGe : G.eval t = ∑ j ∈ Finset.range (n + 1), G.coeff j * t ^ j := eval_eq_sum_range t
  have hHe : H.eval t = ∑ j ∈ Finset.range (n + 1), x j * t ^ j := by
    rw [hH, eval_finsetSum]; simp only [eval_monomial]
  have hdiff : w (G.eval t - H.eval t) < μ := by
    rw [hGe, hHe, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ h0 fun j _ => ?_
    rw [← sub_mul, map_mul, map_pow, ht1, one_pow, mul_one]; exact hx j
  have hHt : μ ≤ w (H.eval t) := hxi ▸ hG1
  have : w (G.eval t) = w (H.eval t) :=
    Valuation.map_eq_of_sub_lt _ (lt_of_lt_of_le hdiff hHt)
  rw [this]; exact hHt

theorem valuation_algebraMap_le_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (c : k) : w (algebraMap k Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; exact bot_le
  · rw [hw c hc]

end ApproximableElements
end Desingularization.SemistableReduction.FormalFlows
