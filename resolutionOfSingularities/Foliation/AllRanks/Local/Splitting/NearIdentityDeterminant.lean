import Foliation.AllRanks.Local.Splitting.IdempotentLifting

universe u

namespace Foliation.AllRanks.Local.Splitting

open Splitting

open Matrix Polynomial

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem norm_sum_le_one_of_forall_le_one {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem isIntegralPoly_mul {p q : Polynomial Ω} (hp : IsIntegralPoly p) (hq : IsIntegralPoly q) : IsIntegralPoly (p * q) := fun n => by
  rw [Polynomial.coeff_mul]
  refine norm_sum_le_one_of_forall_le_one _ _ fun x _ => ?_
  rw [norm_mul]; exact mul_le_one₀ (hp _) (norm_nonneg _) (hq _)

theorem coeff_mul_small_of_isIntegralPoly {p δ : Polynomial Ω} (hp : IsIntegralPoly p) (hδ : ∀ n, ‖δ.coeff n‖ < 1) :
    ∀ n, ‖(p * δ).coeff n‖ < 1 := fun n => by
  rw [Polynomial.coeff_mul]
  refine norm_sum_lt_one_of_forall_lt_one _ _ fun x _ => ?_
  rw [norm_mul]
  calc ‖p.coeff x.1‖ * ‖δ.coeff x.2‖ ≤ 1 * ‖δ.coeff x.2‖ := mul_le_mul_of_nonneg_right (hp _) (norm_nonneg _)
    _ < 1 := by rw [_root_.one_mul]; exact hδ _

theorem isIntegralPoly_sub {p q : Polynomial Ω} (hp : IsIntegralPoly p) (hq : IsIntegralPoly q) : IsIntegralPoly (p - q) := fun n => by
  rw [Polynomial.coeff_sub, sub_eq_add_neg]
  exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (hp n) (by rw [norm_neg]; exact hq n))

theorem isIntegralPoly_add {p q : Polynomial Ω} (hp : IsIntegralPoly p) (hq : IsIntegralPoly q) : IsIntegralPoly (p + q) := fun n => by
  rw [Polynomial.coeff_add]
  exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (hp n) (hq n))

section Mat
variable {n : Type} [Fintype n] [DecidableEq n]

theorem isSmallMatrix_aeval_of_coeff_small {A : Matrix n n Ω} (hA : Statement.IsIntegralMatrix A) (p : Polynomial Ω) (hp : ∀ i, ‖p.coeff i‖ < 1) :
    Statement.IsSmallMatrix (aeval A p) := by
  rw [aeval_eq_sum_range]
  refine isSmallMatrix_sum _ _ fun i _ => fun a b => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  calc ‖p.coeff i‖ * ‖(A ^ i) a b‖ ≤ ‖p.coeff i‖ * 1 := mul_le_mul_of_nonneg_left (isIntegralMatrix_pow' hA i a b) (norm_nonneg _)
    _ < 1 := by rw [_root_.mul_one]; exact hp i

theorem aeval_mul_aeval_comm (A : Matrix n n Ω) (p q : Polynomial Ω) : aeval A p * aeval A q = aeval A q * aeval A p := by
  rw [← _root_.map_mul, ← _root_.map_mul, mul_comm]

theorem mul_aeval_comm_self (A : Matrix n n Ω) (p : Polynomial Ω) : A * aeval A p = aeval A p * A := by
  have := aeval_mul_aeval_comm A X p
  rwa [aeval_X] at this

theorem norm_det_le_one_of_isIntegralMatrix {A : Matrix n n Ω} (hA : Statement.IsIntegralMatrix A) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine norm_sum_le_one_of_forall_le_one _ _ fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rw [one_smul, norm_prod]; exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hA _ _
  · rw [Units.neg_smul, one_smul, norm_neg, norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hA _ _

theorem norm_prod_sub_one_lt_one {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, ‖f i - 1‖ < 1) :
    ‖∏ i ∈ s, f i - 1‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have hs := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hj1 := h j (Finset.mem_insert_self j s)
    have hP : ‖∏ i ∈ s, f i‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (∏ i ∈ s, f i - 1) 1
      rw [sub_add_cancel, norm_one] at this
      exact le_trans this (max_le hs.le le_rfl)
    have e : f j * ∏ i ∈ s, f i - 1 = (f j - 1) * ∏ i ∈ s, f i + (∏ i ∈ s, f i - 1) := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hs)
    rw [norm_mul]
    calc ‖f j - 1‖ * ‖∏ i ∈ s, f i‖ ≤ ‖f j - 1‖ * 1 := mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ < 1 := by rw [_root_.mul_one]; exact hj1

theorem norm_det_sub_one_lt_one {A : Matrix n n Ω} (hA : Statement.IsSmallMatrix (A - 1)) : ‖A.det - 1‖ < 1 := by
  classical
  have hAi : Statement.IsIntegralMatrix A := fun i j => by
    have := IsUltrametricDist.norm_add_le_max ((A - 1) i j) ((1 : Matrix n n Ω) i j)
    rw [Matrix.sub_apply, sub_add_cancel] at this
    refine le_trans this (max_le (hA i j).le ?_)
    rw [Matrix.one_apply]; split_ifs <;> simp
  have hoff : ∀ i j, i ≠ j → ‖A i j‖ < 1 := fun i j hij => by
    have := hA i j; rwa [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero] at this
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
  rw [add_sub_right_comm]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    exact norm_prod_sub_one_lt_one _ _ fun i _ => by
      have := hA i i; rwa [Matrix.sub_apply, Matrix.one_apply_eq] at this
  · refine norm_sum_lt_one_of_forall_lt_one _ _ fun σ hσ => ?_
    have hσ1 : σ ≠ 1 := Finset.ne_of_mem_erase hσ
    obtain ⟨i₀, hi₀⟩ : ∃ i, σ i ≠ i := by
      by_contra hcon; push Not at hcon; exact hσ1 (Equiv.ext hcon)
    have hp : ‖∏ i, A (σ i) i‖ < 1 := by
      rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      calc ‖A (σ i₀) i₀‖ * ∏ x ∈ Finset.univ.erase i₀, ‖A (σ x) x‖ ≤ ‖A (σ i₀) i₀‖ * 1 :=
            mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hAi _ _)
              (norm_nonneg _)
        _ < 1 := by rw [_root_.mul_one]; exact hoff _ _ hi₀
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
    · rwa [one_smul]
    · rwa [Units.neg_smul, one_smul, norm_neg]

theorem norm_det_eq_one_of_isSmallMatrix_sub_one {A : Matrix n n Ω} (hA : Statement.IsSmallMatrix (A - 1)) : ‖A.det‖ = 1 := by
  have h := norm_det_sub_one_lt_one hA
  by_contra hne
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := A.det - 1) (y := 1)
    (by rw [norm_one]; exact h.ne)
  rw [sub_add_cancel, norm_one, max_eq_right h.le] at this
  exact hne this

theorem isUnit_det_and_isIntegralMatrix_inv_of_isSmallMatrix_sub_one {A : Matrix n n Ω} (hA : Statement.IsIntegralMatrix A) (hA1 : Statement.IsSmallMatrix (A - 1)) : IsUnit A.det ∧ Statement.IsIntegralMatrix A⁻¹ := by
  have hd := norm_det_eq_one_of_isSmallMatrix_sub_one hA1
  have hd0 : A.det ≠ 0 := fun h => by rw [h, norm_zero] at hd; exact zero_ne_one hd
  refine ⟨isUnit_iff_ne_zero.2 hd0, fun i j => ?_⟩
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', norm_mul, norm_inv, hd, inv_one,
    _root_.one_mul, Matrix.adjugate_apply]
  refine norm_det_le_one_of_isIntegralMatrix fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact hA a b

end Mat

end Foliation.AllRanks.Local.Splitting
