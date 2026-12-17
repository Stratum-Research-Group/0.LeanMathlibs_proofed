import Desingularization.SemistableReduction.ImmediateRadicialExtensions.BinomialBasis
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (x y : ι → P) {ε : ℝ} (hε : 0 ≤ ε)
    (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) (hy : ∀ i ∈ s, ‖y i‖ ≤ 1) (hxy : ∀ i ∈ s, ‖x i - y i‖ ≤ ε) :
    ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hε]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have e : x a * ∏ i ∈ s, x i - y a * ∏ i ∈ s, y i =
        (x a - y a) * ∏ i ∈ s, x i + y a * (∏ i ∈ s, x i - ∏ i ∈ s, y i) := by ring
    rw [e]
    have hX : ‖∏ i ∈ s, x i‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hX).trans (hxy a (Finset.mem_insert_self a s))
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hy a (Finset.mem_insert_self a s))).trans
        (ih (fun i hi => hx i (Finset.mem_insert_of_mem hi)) (fun i hi => hy i (Finset.mem_insert_of_mem hi))
          (fun i hi => hxy i (Finset.mem_insert_of_mem hi)))

lemma norm_det_sub_det_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) P) {ε : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ i k, ‖M i k‖ ≤ 1) (hN : ∀ i k, ‖N i k‖ ≤ 1) (hMN : ∀ i k, ‖M i k - N i k‖ ≤ ε) :
    ‖M.det - N.det‖ ≤ ε := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε (fun σ _ => ?_)
  rw [← smul_sub]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]
    exact norm_prod_sub_prod_le _ _ _ hε (fun i _ => hM _ _) (fun i _ => hN _ _) (fun i _ => hMN _ _)
  · rw [h, Units.neg_smul, one_smul, norm_neg]
    exact norm_prod_sub_prod_le _ _ _ hε (fun i _ => hM _ _) (fun i _ => hN _ _) (fun i _ => hMN _ _)

def shearMatrix {n : ℕ} (a₀ : Fin n) (lam : Fin n → P) : Matrix (Fin n) (Fin n) P :=
  Matrix.of fun m c => (if m = c then 1 else 0) - (if m = a₀ then 0 else lam m) * (if c = a₀ then 1 else 0)

lemma det_shearMatrix {n : ℕ} (a₀ : Fin n) (lam : Fin n → P) : (shearMatrix a₀ lam).det = 1 := by
  have : shearMatrix a₀ lam = 1 + Matrix.replicateCol Unit (fun m => -(if m = a₀ then 0 else lam m)) *
      Matrix.replicateRow Unit (fun c => if c = a₀ then (1 : P) else 0) := by
    ext m c
    simp [shearMatrix, Matrix.one_apply, Matrix.replicateCol, Matrix.replicateRow, Matrix.mul_apply]
    split_ifs <;> ring
  rw [this, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct]
  rw [add_eq_left]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  split_ifs with h <;> simp [h]

lemma norm_det_eq_one_of_near_shearMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) P) (a₀ : Fin n) (lam : Fin n → P) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hM : ∀ i k, ‖M i k‖ ≤ 1) (hlam : ∀ m, ‖lam m‖ ≤ 1)
    (hMN : ∀ i k, ‖M i k - shearMatrix a₀ lam i k‖ ≤ ε) : ‖M.det‖ = 1 := by
  have hN : ∀ i k, ‖shearMatrix a₀ lam i k‖ ≤ 1 := fun i k => by
    simp only [shearMatrix, Matrix.of_apply]
    refine (Desingularization.NonarchimedeanAnalysis.DividedDifferenceEstimates.norm_sub_le_max _ _).trans (max_le (by split_ifs <;> simp) ?_)
    rw [norm_mul]
    refine mul_le_one₀ (by split_ifs <;> simp [hlam]) (norm_nonneg _) (by split_ifs <;> simp)
  have h := norm_det_sub_det_le M (shearMatrix a₀ lam) hε0 hM hN hMN
  rw [det_shearMatrix] at h
  have hlt : ‖M.det - 1‖ < ‖(1 : P)‖ := by rw [norm_one]; exact h.trans_lt hε
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt hlt)
  rw [sub_add_cancel, max_eq_right hlt.le, norm_one] at this; exact this

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators
