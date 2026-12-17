import Mathlib
open Matrix

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.UltraproductField

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

def integralModule (M : Matrix (Fin j) (Fin j) P) : Prop := ∀ a b, ‖M a b‖ ≤ 1

lemma norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → P) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

lemma norm_det_le_prod (M : Matrix (Fin j) (Fin j) P) (r : Fin j → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i k, ‖M i k‖ ≤ r i) : ‖M.det‖ ≤ ∏ i, r i := by
  rw [det_apply]
  refine norm_sum_le _ _ (Finset.prod_nonneg fun i _ => hr i) fun σ _ => ?_
  have h1 : ‖(Equiv.Perm.sign σ • ∏ i, M (σ i) i : P)‖ = ‖∏ i, M (σ i) i‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  rw [h1, norm_prod]
  calc ∏ i, ‖M (σ i) i‖ ≤ ∏ i, r (σ i) :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h _ _
    _ = ∏ i, r i := Equiv.prod_comp σ r

lemma norm_det_le_one {M : Matrix (Fin j) (Fin j) P} (h : integralModule M) : ‖M.det‖ ≤ 1 := by
  have := norm_det_le_prod M (fun _ => 1) (fun _ => zero_le_one) h
  simpa using this

lemma adjugate_integral {M : Matrix (Fin j) (Fin j) P} (h : integralModule M) : integralModule M.adjugate := by
  intro a b
  rw [adjugate_apply]
  apply norm_det_le_one
  intro a' b'
  rw [updateRow_apply]
  split_ifs
  · by_cases hb : b' = a
    · subst hb; simp
    · simp [hb]
  · exact h _ _

lemma mul_integral {M M' : Matrix (Fin j) (Fin j) P} (h : integralModule M) (h' : integralModule M') : integralModule (M * M') := by
  intro a b
  rw [Matrix.mul_apply]
  refine norm_sum_le _ _ zero_le_one fun k _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (h _ _) (norm_nonneg _) (h' _ _)

lemma one_integral : integralModule (1 : Matrix (Fin j) (Fin j) P) := by
  intro a b
  rw [Matrix.one_apply]; split_ifs <;> simp

lemma inv_eq_smul_adjugate (M : Matrix (Fin j) (Fin j) P) : M⁻¹ = M.det⁻¹ • M.adjugate := by
  rw [inv_def, Ring.inverse_eq_inv']

lemma norm_inv_le {M : Matrix (Fin j) (Fin j) P} (hM : integralModule M) (a b : Fin j) :
    ‖M⁻¹ a b‖ ≤ ‖M.det‖⁻¹ := by
  rw [inv_eq_smul_adjugate M, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv]
  exact mul_le_of_le_one_right (inv_nonneg.2 (norm_nonneg _)) (adjugate_integral hM a b)

lemma norm_vecMul_le (x : Fin j → P) (M : Matrix (Fin j) (Fin j) P) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ a b, ‖M a b‖ ≤ R) : ‖x ᵥ* M‖ ≤ ‖x‖ * R := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) hR)).2 fun k => ?_
  change ‖∑ i, x i * M i k‖ ≤ _
  refine norm_sum_le _ _ (mul_nonneg (norm_nonneg _) hR) fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul (norm_le_pi_norm x i) (h _ _) (norm_nonneg _) (norm_nonneg _)

lemma vecMul_integral (x : Fin j → P) {M : Matrix (Fin j) (Fin j) P} (h : integralModule M) : ‖x ᵥ* M‖ ≤ ‖x‖ := by
  simpa using norm_vecMul_le x M zero_le_one h

end Desingularization.SemistableReduction.RegularModels.HullDynamics.UltraproductField
