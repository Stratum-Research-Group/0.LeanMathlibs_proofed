import Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalPBasisProperties
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Polynomial

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.TriangularFrameApproximation

section
variable {Ω : Type u} [NormedField Ω] [IsAlgClosed Ω]

lemma exists_norm_between_of_norm_ne_one (x : Ω) (hx0 : x ≠ 0) (hx1 : ‖x‖ ≠ 1) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    ∃ t : Ω, r < ‖t‖ ∧ ‖t‖ < s := by
  have hs : 0 < s := lt_of_le_of_lt hr hrs
  obtain ⟨x₁, hx₁0, hx₁⟩ : ∃ x₁ : Ω, x₁ ≠ 0 ∧ ‖x₁‖ < 1 := by
    rcases lt_or_gt_of_ne hx1 with h | h
    · exact ⟨x, hx0, h⟩
    · refine ⟨x⁻¹, inv_ne_zero hx0, ?_⟩
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ h
  have hg : 0 < ‖x₁‖ := norm_pos_iff.2 hx₁0
  have hβ : r / s < 1 := (div_lt_one hs).2 hrs
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hg hβ
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, pow_zero] at hN
      linarith
    · exact h
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x₁ hN0
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hN0.ne'] at hy
    exact hx₁0 hy.symm
  set μ := ‖y‖ with hμ
  have hμ0 : 0 < μ := norm_pos_iff.2 hy0
  have hμN : μ ^ N = ‖x₁‖ := by rw [hμ, ← norm_pow, hy]
  have hμβ : r / s < μ := by
    by_contra h
    push Not at h
    have := pow_le_pow_left₀ hμ0.le h N
    linarith
  have hμ1 : μ < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow₀ (n := N) h
    linarith
  have ha : 1 < μ⁻¹ := one_lt_inv₀ hμ0 |>.2 hμ1
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hs ha
  refine ⟨y⁻¹ ^ n, ?_, ?_⟩
  · rw [norm_zpow, norm_inv, ← hμ]
    have e : μ⁻¹ ^ (n + 1) = μ⁻¹ ^ n * μ⁻¹ := zpow_add_one₀ (inv_ne_zero hμ0.ne') n
    rw [e] at hn2
    have h1 : s * μ ≤ μ⁻¹ ^ n := by
      have := mul_le_mul_of_nonneg_right hn2 hμ0.le
      rwa [mul_assoc, inv_mul_cancel₀ hμ0.ne', mul_one] at this
    have h2 : r < s * μ := by
      have := (div_lt_iff₀ hs).1 hμβ
      linarith
    linarith
  · rw [norm_zpow, norm_inv, ← hμ]
    exact hn1

lemma norm_eval_eq_of_forall_roots_norm_eq (P : Polynomial Ω) (x y : Ω) (h : ∀ τ ∈ P.roots, ‖x - τ‖ = ‖y - τ‖) :
    ‖P.eval x‖ = ‖P.eval y‖ := by
  have hP := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P))
  rw [← hP, eval_mul, eval_mul, eval_C, eval_C, norm_mul, norm_mul, eval_multiset_prod,
    eval_multiset_prod]
  congr 1
  rw [← normHom_apply, ← normHom_apply, map_multiset_prod, map_multiset_prod, Multiset.map_map,
    Multiset.map_map, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro τ hτ
  simp only [Function.comp_apply, eval_sub, eval_X, eval_C, normHom_apply]
  exact h τ hτ

end

end Desingularization.SemistableReduction.AdditivePolynomials.TriangularFrameApproximation
