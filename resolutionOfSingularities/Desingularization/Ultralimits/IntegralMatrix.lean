import Mathlib

open Matrix

universe u
namespace Desingularization.Ultralimits.UltralimitNorm

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

def IsIntegralMatrix (M : Matrix (Fin j) (Fin j) P) : Prop := ∀ a b, ‖M a b‖ ≤ 1

lemma norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → P) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

lemma norm_det_le_prod (M : Matrix (Fin j) (Fin j) P) (r : Fin j → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i k, ‖M i k‖ ≤ r i) : ‖M.det‖ ≤ ∏ i, r i := by
  rw [det_apply]
  refine norm_sum_le_of_forall_le _ _ (Finset.prod_nonneg fun i _ => hr i) fun σ _ => ?_
  have h1 : ‖(Equiv.Perm.sign σ • ∏ i, M (σ i) i : P)‖ = ‖∏ i, M (σ i) i‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  rw [h1, norm_prod]
  calc ∏ i, ‖M (σ i) i‖ ≤ ∏ i, r (σ i) :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h _ _
    _ = ∏ i, r i := Equiv.prod_comp σ r

lemma norm_det_le_one_of_isIntegralMatrix {M : Matrix (Fin j) (Fin j) P} (h : IsIntegralMatrix M) : ‖M.det‖ ≤ 1 := by
  have := norm_det_le_prod M (fun _ => 1) (fun _ => zero_le_one) h
  simpa using this

lemma isIntegralMatrix_adjugate {M : Matrix (Fin j) (Fin j) P} (h : IsIntegralMatrix M) : IsIntegralMatrix M.adjugate := by
  intro a b
  rw [adjugate_apply]
  apply norm_det_le_one_of_isIntegralMatrix
  intro a' b'
  rw [updateRow_apply]
  split_ifs
  · by_cases hb : b' = a
    · subst hb; simp
    · simp [hb]
  · exact h _ _

lemma isIntegralMatrix_mul {M M' : Matrix (Fin j) (Fin j) P} (h : IsIntegralMatrix M) (h' : IsIntegralMatrix M') : IsIntegralMatrix (M * M') := by
  intro a b
  rw [Matrix.mul_apply]
  refine norm_sum_le_of_forall_le _ _ zero_le_one fun k _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (h _ _) (norm_nonneg _) (h' _ _)

lemma isIntegralMatrix_one : IsIntegralMatrix (1 : Matrix (Fin j) (Fin j) P) := by
  intro a b
  rw [Matrix.one_apply]; split_ifs <;> simp

lemma inv_eq_det_inv_smul_adjugate (M : Matrix (Fin j) (Fin j) P) : M⁻¹ = M.det⁻¹ • M.adjugate := by
  rw [inv_def, Ring.inverse_eq_inv']

lemma norm_inv_apply_le_norm_det_inv {M : Matrix (Fin j) (Fin j) P} (hM : IsIntegralMatrix M) (a b : Fin j) :
    ‖M⁻¹ a b‖ ≤ ‖M.det‖⁻¹ := by
  rw [inv_eq_det_inv_smul_adjugate M, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv]
  exact mul_le_of_le_one_right (inv_nonneg.2 (norm_nonneg _)) (isIntegralMatrix_adjugate hM a b)

lemma norm_vecMul_le_mul (x : Fin j → P) (M : Matrix (Fin j) (Fin j) P) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ a b, ‖M a b‖ ≤ R) : ‖x ᵥ* M‖ ≤ ‖x‖ * R := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) hR)).2 fun k => ?_
  change ‖∑ i, x i * M i k‖ ≤ _
  refine norm_sum_le_of_forall_le _ _ (mul_nonneg (norm_nonneg _) hR) fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul (norm_le_pi_norm x i) (h _ _) (norm_nonneg _) (norm_nonneg _)

lemma norm_vecMul_le_of_isIntegralMatrix (x : Fin j → P) {M : Matrix (Fin j) (Fin j) P} (h : IsIntegralMatrix M) : ‖x ᵥ* M‖ ≤ ‖x‖ := by
  simpa using norm_vecMul_le_mul x M zero_le_one h

end Desingularization.Ultralimits.UltralimitNorm
