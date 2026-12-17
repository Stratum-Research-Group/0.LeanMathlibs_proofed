import Mathlib

open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.OneParameterFlows.JetSeparation

variable {Ω : Type*} [Field Ω] (w : Valuation Ω ℝ≥0)

def HasIntegralCoeffs (G : MvPolynomial (Fin 2) Ω) : Prop := ∀ d, w (G.coeff d) ≤ 1

private lemma valuation_natCast_le_one (n : ℕ) : w (n : Ω) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.map_add _ _).trans (max_le ih (by simp))

theorem hasIntegralCoeffs_pderiv {G : MvPolynomial (Fin 2) Ω} (hG : HasIntegralCoeffs w G) (i : Fin 2) :
    HasIntegralCoeffs w (pderiv i G) := by
  intro d
  rw [coeff_pderiv, map_mul]
  have h1 : w ((d i : Ω) + 1) ≤ 1 := by
    have := valuation_natCast_le_one w (d i + 1)
    push_cast at this
    exact this
  calc _ ≤ 1 * 1 := mul_le_mul' (hG _) h1
    _ = 1 := one_mul 1

theorem hasIntegralCoeffs_map_algebraMap {k : Type*} [Field k] [Algebra k Ω]
    (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (q : MvPolynomial (Fin 2) k) :
    HasIntegralCoeffs w (map (algebraMap k Ω) q) := by
  intro d
  rw [coeff_map]
  by_cases h : q.coeff d = 0
  · simp [h]
  · exact (hw _ h).le

private lemma hasIntegralCoeffs_map_integer_subtype (p : MvPolynomial (Fin 2) w.integer) :
    HasIntegralCoeffs w (map w.integer.subtype p) := by
  intro d
  rw [coeff_map]
  exact (p.coeff d).2

private lemma exists_map_integer_subtype_eq {G : MvPolynomial (Fin 2) Ω} (hG : HasIntegralCoeffs w G) :
    ∃ G' : MvPolynomial (Fin 2) w.integer, map w.integer.subtype G' = G := by
  have : G ∈ Set.range (MvPolynomial.map w.integer.subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨⟨G.coeff n, hG n⟩, rfl⟩
  exact this

theorem valuation_eval_le_one {G : MvPolynomial (Fin 2) Ω} (hG : HasIntegralCoeffs w G) {P : Fin 2 → Ω}
    (hP : ∀ i, w (P i) ≤ 1) : w (eval P G) ≤ 1 := by
  obtain ⟨G', rfl⟩ := exists_map_integer_subtype_eq w hG
  clear hG
  induction G' using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, eval_C]
    exact a.2
  | add p q hp hq =>
    simp only [map_add] at hp hq ⊢
    exact (w.map_add _ _).trans (max_le hp hq)
  | mul_X p n hp =>
    simp only [map_mul, map_X, eval_X] at hp ⊢
    calc _ ≤ 1 * 1 := mul_le_mul' hp (hP n)
      _ = 1 := one_mul 1

private lemma valuation_sub_le_max (P Q : Fin 2 → Ω) (n : Fin 2) :
    w (Q n - P n) ≤ max (w (Q 0 - P 0)) (w (Q 1 - P 1)) := by
  fin_cases n
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem valuation_eval_sub_le_max {G : MvPolynomial (Fin 2) Ω} (hG : HasIntegralCoeffs w G) {P Q : Fin 2 → Ω}
    (hP : ∀ i, w (P i) ≤ 1) (hQ : ∀ i, w (Q i) ≤ 1) :
    w (eval Q G - eval P G) ≤ max (w (Q 0 - P 0)) (w (Q 1 - P 1)) := by
  obtain ⟨G', rfl⟩ := exists_map_integer_subtype_eq w hG
  clear hG
  induction G' using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : eval Q (map w.integer.subtype (p + q)) - eval P (map w.integer.subtype (p + q)) =
        (eval Q (map w.integer.subtype p) - eval P (map w.integer.subtype p)) +
          (eval Q (map w.integer.subtype q) - eval P (map w.integer.subtype q)) := by
      simp only [map_add]; ring
    rw [e]
    exact (w.map_add _ _).trans (max_le hp hq)
  | mul_X p n hp =>
    have e : eval Q (map w.integer.subtype (p * X n)) - eval P (map w.integer.subtype (p * X n)) =
        (eval Q (map w.integer.subtype p) - eval P (map w.integer.subtype p)) * Q n +
          eval P (map w.integer.subtype p) * (Q n - P n) := by
      simp only [map_mul, map_X, eval_X]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      calc _ ≤ max (w (Q 0 - P 0)) (w (Q 1 - P 1)) * 1 := mul_le_mul' hp (hQ n)
        _ = _ := mul_one _
    · rw [map_mul]
      calc _ ≤ 1 * max (w (Q 0 - P 0)) (w (Q 1 - P 1)) :=
            mul_le_mul' (valuation_eval_le_one w (hasIntegralCoeffs_map_integer_subtype w p) hP) (valuation_sub_le_max w P Q n)
        _ = _ := one_mul _

theorem valuation_taylor_remainder_le_sq {G : MvPolynomial (Fin 2) Ω} (hG : HasIntegralCoeffs w G) {P Q : Fin 2 → Ω}
    (hP : ∀ i, w (P i) ≤ 1) (hQ : ∀ i, w (Q i) ≤ 1) :
    w (eval Q G - eval P G - (eval P (pderiv 0 G) * (Q 0 - P 0) + eval P (pderiv 1 G) * (Q 1 - P 1)))
      ≤ max (w (Q 0 - P 0)) (w (Q 1 - P 1)) ^ 2 := by
  obtain ⟨G', rfl⟩ := exists_map_integer_subtype_eq w hG
  clear hG
  induction G' using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add] at hp hq ⊢
    have e : ∀ a b c d e f g h : Ω, a + b - (c + d) - ((e + f) * (Q 0 - P 0) + (g + h) * (Q 1 - P 1))
        = (a - c - (e * (Q 0 - P 0) + g * (Q 1 - P 1))) + (b - d - (f * (Q 0 - P 0) + h * (Q 1 - P 1))) := by
      intros; ring
    rw [e]
    exact (w.map_add _ _).trans (max_le hp hq)
  | mul_X p n hp =>
    set g := map w.integer.subtype p with hg
    have key : eval Q (map w.integer.subtype (p * X n)) - eval P (map w.integer.subtype (p * X n)) -
        (eval P (pderiv 0 (map w.integer.subtype (p * X n))) * (Q 0 - P 0) +
          eval P (pderiv 1 (map w.integer.subtype (p * X n))) * (Q 1 - P 1)) =
        P n * (eval Q g - eval P g - (eval P (pderiv 0 g) * (Q 0 - P 0) +
          eval P (pderiv 1 g) * (Q 1 - P 1))) + (Q n - P n) * (eval Q g - eval P g) := by
      rw [map_mul, map_X, ← hg]
      fin_cases n <;> simp <;> ring
    rw [key]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      calc _ ≤ 1 * max (w (Q 0 - P 0)) (w (Q 1 - P 1)) ^ 2 := mul_le_mul' (hP n) hp
        _ = _ := one_mul _
    · rw [map_mul, sq]
      exact mul_le_mul' (valuation_sub_le_max w P Q n) (valuation_eval_sub_le_max w (hasIntegralCoeffs_map_integer_subtype w p) hP hQ)

theorem valuation_sub_snd_le_fst_of_branch {G : MvPolynomial (Fin 2) Ω} (hG : HasIntegralCoeffs w G) {P Q : Fin 2 → Ω}
    (hP : ∀ i, w (P i) ≤ 1) (hP0 : eval P G = 0) (hQ0 : eval Q G = 0)
    (hY : w (eval P (pderiv 1 G)) = 1) (h0 : w (Q 0 - P 0) < 1) (h1 : w (Q 1 - P 1) < 1) :
    w (Q 1 - P 1) ≤ w (Q 0 - P 0) := by
  by_contra hlt
  rw [not_le] at hlt
  have hQ : ∀ i, w (Q i) ≤ 1 := by
    intro i
    have e : Q i = (Q i - P i) + P i := by ring
    rw [e]
    refine (w.map_add _ _).trans (max_le ?_ (hP i))
    fin_cases i
    · exact h0.le
    · exact h1.le
  have ht := valuation_taylor_remainder_le_sq w hG hP hQ
  rw [hP0, hQ0, max_eq_right hlt.le, sub_self, zero_sub, Valuation.map_neg] at ht
  have ha : w (eval P (pderiv 0 G)) ≤ 1 := valuation_eval_le_one w (hasIntegralCoeffs_pderiv w hG 0) hP
  have hsmall : w (eval P (pderiv 0 G) * (Q 0 - P 0)) < w (eval P (pderiv 1 G) * (Q 1 - P 1)) := by
    rw [map_mul, map_mul, hY, one_mul]
    calc _ ≤ 1 * w (Q 0 - P 0) := mul_le_mul' ha le_rfl
      _ = _ := one_mul _
      _ < _ := hlt
  rw [Valuation.map_add_eq_of_lt_right w hsmall, map_mul, hY, one_mul] at ht
  have hpos : 0 < w (Q 1 - P 1) := lt_of_le_of_lt (by simp) hlt
  have : w (Q 1 - P 1) ^ 2 < w (Q 1 - P 1) := by
    rw [sq]
    calc w (Q 1 - P 1) * w (Q 1 - P 1) < w (Q 1 - P 1) * 1 := mul_lt_mul_of_pos_left h1 hpos
      _ = _ := mul_one _
  exact absurd ht (not_le.2 this)

theorem exists_aeval_sub_aeval_eq_sum_mul_sub {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (q : MvPolynomial (Fin 2) k) (P Q : Fin 2 → A) :
    ∃ V₀ ∈ Algebra.adjoin k (Set.range P ∪ Set.range Q),
      ∃ V₁ ∈ Algebra.adjoin k (Set.range P ∪ Set.range Q),
        aeval Q q - aeval P q = (Q 0 - P 0) * V₀ + (Q 1 - P 1) * V₁ := by
  have hPm : ∀ p : MvPolynomial (Fin 2) k, aeval P p ∈ Algebra.adjoin k (Set.range P ∪ Set.range Q) := by
    intro p
    refine Algebra.adjoin_mono Set.subset_union_left ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  have hQm : ∀ j, Q j ∈ Algebra.adjoin k (Set.range P ∪ Set.range Q) :=
    fun j => Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add p q hp hq =>
    obtain ⟨a0, ha0, a1, ha1, hpe⟩ := hp
    obtain ⟨b0, hb0, b1, hb1, hqe⟩ := hq
    refine ⟨a0 + b0, add_mem ha0 hb0, a1 + b1, add_mem ha1 hb1, ?_⟩
    simp only [map_add]
    linear_combination hpe + hqe
  | mul_X p n hp =>
    obtain ⟨a0, ha0, a1, ha1, hpe⟩ := hp
    obtain rfl | rfl : n = 0 ∨ n = 1 := by fin_cases n <;> simp
    · refine ⟨Q 0 * a0 + aeval P p, add_mem (mul_mem (hQm 0) ha0) (hPm p), Q 0 * a1,
        mul_mem (hQm 0) ha1, ?_⟩
      simp only [map_mul, aeval_X]
      linear_combination (Q 0) * hpe
    · refine ⟨Q 1 * a0, mul_mem (hQm 1) ha0, Q 1 * a1 + aeval P p,
        add_mem (mul_mem (hQm 1) ha1) (hPm p), ?_⟩
      simp only [map_mul, aeval_X]
      linear_combination (Q 1) * hpe

end Desingularization.SemistableReduction.OneParameterFlows.JetSeparation
