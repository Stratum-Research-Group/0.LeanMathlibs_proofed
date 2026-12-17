import Mathlib

open scoped NNReal
open Polynomial

namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

theorem exists_eq_div_valuation_eq_one_of_aeval_eq_zero {A K : Type*} [CommRing A] [Field K] [Algebra A K] (w : Valuation K ℝ≥0)
    (hw : ∀ a : A, w (algebraMap A K a) ≤ 1)
    (hic : ∀ z : K, IsIntegral A z → ∃ a : A, algebraMap A K a = z)
    (g : K) (hg : w g ≤ 1) :
    ∀ (d : ℕ) (p : A[X]), p.natDegree ≤ d → aeval g p = 0 →
      (∃ i, w (algebraMap A K (p.coeff i)) = 1) →
      ∃ a b : A, w (algebraMap A K b) = 1 ∧ g = algebraMap A K a / algebraMap A K b := by
  intro d
  induction d with
  | zero =>
    intro p hd h0 ⟨i, hi⟩
    exfalso
    have hp : p = C (p.coeff 0) := eq_C_of_natDegree_le_zero hd
    have h1 : algebraMap A K (p.coeff 0) = 0 := by
      rw [hp] at h0
      simpa using h0
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [h1] at hi; simp at hi
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)] at hi; simp at hi
  | succ d ih =>
    intro p hd h0 ⟨i, hi⟩
    by_cases hlt : p.natDegree ≤ d
    · exact ih p hlt h0 ⟨i, hi⟩
    have hdeg : p.natDegree = d + 1 := by omega
    obtain ⟨b, hb⟩ := hic _ (isIntegral_leadingCoeff_smul p g h0)
    have hb' : algebraMap A K b = algebraMap A K p.leadingCoeff * g := by
      rw [hb, Algebra.smul_def]
    by_cases hl : w (algebraMap A K p.leadingCoeff) = 1
    · refine ⟨b, p.leadingCoeff, hl, ?_⟩
      have hne : algebraMap A K p.leadingCoeff ≠ 0 := by
        intro h; rw [h] at hl; simp at hl
      rw [hb']; field_simp
    have hl' : w (algebraMap A K p.leadingCoeff) < 1 := lt_of_le_of_ne (hw _) hl
    have hwb : w (algebraMap A K b) < 1 := by
      rw [hb', map_mul]
      calc w (algebraMap A K p.leadingCoeff) * w g ≤ w (algebraMap A K p.leadingCoeff) * 1 :=
            mul_le_mul' le_rfl hg
        _ < 1 := by simpa using hl'
    have hsplit := eraseLead_add_C_mul_X_pow p
    refine ih (C b * X ^ d + p.eraseLead) ?_ ?_ ?_
    · refine natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le b d) ?_
      have := eraseLead_natDegree_le p
      omega
    · have h2 : aeval g p = aeval g p.eraseLead + algebraMap A K p.leadingCoeff * g ^ (d + 1) := by
        conv_lhs => rw [← hsplit]
        simp [hdeg]
      rw [h0] at h2
      simp only [map_add, map_mul, aeval_C, map_pow, aeval_X]
      rw [hb', h2]; ring
    · have hi1 : i ≠ d + 1 := by
        rintro rfl
        apply hl
        rw [← hi, leadingCoeff, hdeg]
      have hi2 : i ≤ d + 1 := by
        by_contra hcon
        rw [coeff_eq_zero_of_natDegree_lt (by omega)] at hi; simp at hi
      refine ⟨i, ?_⟩
      have hc : (C b * X ^ d + p.eraseLead).coeff i = (if i = d then b else 0) + p.coeff i := by
        rw [coeff_add, coeff_C_mul_X_pow, eraseLead_coeff_of_ne _ (by rw [hdeg]; exact hi1)]
      rw [hc]
      split_ifs with hid
      · rw [map_add]
        rw [Valuation.map_add_eq_of_lt_right _ (by rw [hi]; exact hwb), hi]
      · simpa using hi

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
