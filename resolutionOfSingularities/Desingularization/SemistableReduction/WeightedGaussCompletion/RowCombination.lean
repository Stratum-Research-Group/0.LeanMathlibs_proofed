import Desingularization.SemistableReduction.WeightedGaussCompletion.LowerTriangularMatrix
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.TriangularFrameApproximation

section
variable {m : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E]

noncomputable def addRowCombination (T : Fin m) (y : Fin m → E) (B : Matrix (Fin m) (Fin m) E) :
    Matrix (Fin m) (Fin m) E :=
  (1 + Matrix.of fun a l => if a = T then y l else 0) * B

lemma norm_mul_inv_row_sub_le_mul {P₁ P₂ Q : Matrix (Fin m) (Fin m) E} (h1 : IsLowerTriangular P₁) (h2 : IsLowerTriangular P₂)
    (hd2 : ∀ a, P₂ a a ≠ 0) (hd : ∀ a, P₁ a a = P₂ a a) (T : Fin m) {κ σ : ℝ} (hκ : 0 ≤ κ)
    (hσ : 0 ≤ σ) (hG : ∀ k, k < T → ‖(P₁ * P₂⁻¹) T k‖ ≤ κ)
    (hR : ∀ k, k < T → ∀ l, ‖(P₂ * Q⁻¹) k l‖ ≤ σ) (l : Fin m) :
    ‖(P₁ * Q⁻¹) T l - (P₂ * Q⁻¹) T l‖ ≤ κ * σ := by
  have e : P₁ * Q⁻¹ = (P₁ * P₂⁻¹) * (P₂ * Q⁻¹) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P₂⁻¹, Matrix.nonsing_inv_mul _ (h2.isUnit_det hd2),
      Matrix.one_mul]
  have e2 : (P₁ * Q⁻¹) T l - (P₂ * Q⁻¹) T l = ((P₁ * P₂⁻¹ - 1) * (P₂ * Q⁻¹)) T l := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← e, Matrix.sub_apply]
  rw [e2]
  have hGd : (P₁ * P₂⁻¹) T T = 1 := h1.mul_inv_apply_diag_eq_one h2 hd2 hd T
  have hGl : IsLowerTriangular (P₁ * P₂⁻¹) := h1.mul (h2.inv hd2)
  refine norm_mul_apply_le T l (mul_nonneg hκ hσ) fun k => ?_
  rcases lt_trichotomy k T with hk | hk | hk
  · rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hk), sub_zero, norm_mul]
    exact mul_le_mul (hG k hk) (hR k hk l) (norm_nonneg _) hκ
  · rw [hk, Matrix.sub_apply, hGd, Matrix.one_apply_eq, sub_self, zero_mul, norm_zero]
    exact mul_nonneg hκ hσ
  · rw [Matrix.sub_apply, hGl T k hk, Matrix.one_apply_ne (ne_of_lt hk), sub_zero, zero_mul,
      norm_zero]
    exact mul_nonneg hκ hσ

lemma addRowCombination_norm_mul_inv_le_mul {A B : Matrix (Fin m) (Fin m) E} (hAl : IsLowerTriangular A) (hBl : IsLowerTriangular B)
    (hcB : ∀ a, B a a ≠ 0) (hd : ∀ a, A a a = B a a) (T : Fin m) (y : Fin m → E)
    (hy : ∀ l, T ≤ l → y l = 0) {σ τ : ℝ} (hσ : 1 ≤ σ) (hτ : 1 ≤ τ)
    (hG : ∀ a : Fin m, a < T → ∀ l, ‖(A * B⁻¹) a l‖ ≤ σ ∧ ‖(B * A⁻¹) a l‖ ≤ σ)
    (hT : ∀ l, l < T → ‖(A * B⁻¹) T l - y l‖ ≤ τ) :
    IsLowerTriangular (addRowCombination T y B) ∧ (∀ a, addRowCombination T y B a a = B a a) ∧
    ∀ a : Fin m, a ≤ T → ∀ l,
      ‖(A * (addRowCombination T y B)⁻¹) a l‖ ≤ τ * σ ∧ ‖(addRowCombination T y B * A⁻¹) a l‖ ≤ τ * σ := by
  set N : Matrix (Fin m) (Fin m) E := Matrix.of fun a l => if a = T then y l else 0 with hN
  have hyT : y T = 0 := hy T le_rfl
  have hNN : N * N = 0 := by
    ext a l
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [hN, Matrix.of_apply]
    by_cases ha : a = T <;> by_cases hk : k = T <;> simp [ha, hk, hyT]
  have hEinv : (1 + N)⁻¹ = 1 - N := Matrix.inv_eq_right_inv (by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hNN, sub_zero,
      sub_add_cancel])
  have hEl : IsLowerTriangular (1 + N) := by
    intro a l hal
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hal)]
    simp only [hN, Matrix.of_apply]
    by_cases ha : a = T
    · rw [ha] at hal; simp [ha, hy l hal.le]
    · simp [ha]
  have hEd : ∀ a, (1 + N) a a = 1 := by
    intro a
    rw [Matrix.add_apply, Matrix.one_apply_eq]
    simp only [hN, Matrix.of_apply]
    by_cases ha : a = T
    · simp [ha, hyT]
    · simp [ha]
  have hB' : addRowCombination T y B = (1 + N) * B := rfl
  rw [hB']
  set B' := (1 + N) * B with hB'def
  have hB'l : IsLowerTriangular B' := hEl.mul hBl
  have hB'd : ∀ a, B' a a = B a a := fun a => by rw [hB'def, hEl.mul_apply_diag hBl, hEd, one_mul]
  have hcB' : ∀ a, B' a a ≠ 0 := fun a => by rw [hB'd]; exact hcB a
  refine ⟨hB'l, hB'd, ?_⟩
  intro a ha l
  have hdn : ∀ a, A a a ≠ 0 := fun a => by rw [hd a]; exact hcB a
  have hpos : 0 ≤ σ := le_trans zero_le_one hσ
  have hK : σ ≤ τ * σ := le_mul_of_one_le_left hpos hτ
  have hK1 : τ ≤ τ * σ := le_mul_of_one_le_right (le_trans zero_le_one hτ) hσ
  have h1K : 1 ≤ τ * σ := le_trans hτ hK1
  set X := A * B⁻¹ with hX
  set Y := B * A⁻¹ with hY
  have hXd : X T T = 1 := hAl.mul_inv_apply_diag_eq_one hBl hcB hd T
  have eU : A * B'⁻¹ = X - X * N := by
    rw [hB'def, Matrix.mul_inv_rev, hEinv, hX, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub,
      Matrix.mul_assoc]
  have hXl : IsLowerTriangular X := hAl.mul (hBl.inv hcB)
  have eV : B' * A⁻¹ = (1 + N) * Y := by rw [hB'def, hY, Matrix.mul_assoc]
  have hXN : ∀ a l, (X * N) a l = X a T * y l := by
    intro a l
    rw [Matrix.mul_apply, Finset.sum_eq_single T (fun k _ hk => by simp [hN, hk])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [hN]
  have hNY : ∀ a l, a ≠ T → ((1 + N) * Y) a l = Y a l := by
    intro a l ha
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
    simp [hN, ha]
  have hUlow : ∀ a : Fin m, a < T → ∀ l, (A * B'⁻¹) a l = X a l := by
    intro a ha l
    rw [eU, Matrix.sub_apply, hXN, hXl a T ha, zero_mul, sub_zero]
  have hVlow : ∀ a : Fin m, a < T → ∀ l, (B' * A⁻¹) a l = Y a l := by
    intro a ha l
    rw [eV, hNY a l (ne_of_lt ha)]
  have hUT : ∀ l, l < T → ‖(A * B'⁻¹) T l‖ ≤ τ := by
    intro l hl
    rw [eU, Matrix.sub_apply, hXN, hXd, one_mul]
    exact hT l hl
  have hUT' : ∀ l, ‖(A * B'⁻¹) T l‖ ≤ τ * σ := by
    intro l
    rcases lt_trichotomy l T with hl | hl | hl
    · exact (hUT l hl).trans hK1
    · rw [hl, hAl.mul_inv_apply_diag_eq_one hB'l hcB' (fun a => by rw [hd, hB'd]) T, norm_one]
      exact h1K
    · rw [(hAl.mul (hB'l.inv hcB')) T l hl, norm_zero]
      exact le_trans zero_le_one h1K
  rcases lt_or_eq_of_le ha with ha | ha
  · rw [hUlow a ha l, hVlow a ha l]
    exact ⟨(hG a ha l).1.trans hK, (hG a ha l).2.trans hK⟩
  · rw [ha]
    refine ⟨hUT' l, ?_⟩
    have hU1 : (A * B'⁻¹) * (B' * A⁻¹) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc B'⁻¹, Matrix.nonsing_inv_mul _ (hB'l.isUnit_det hcB'),
        Matrix.one_mul, Matrix.mul_nonsing_inv _ (hAl.isUnit_det hdn)]
    have eV2 : B' * A⁻¹ = 1 - (A * B'⁻¹ - 1) * (B' * A⁻¹) := by
      rw [Matrix.sub_mul, hU1, Matrix.one_mul, sub_sub_cancel]
    rw [eV2, Matrix.sub_apply]
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · rw [Matrix.one_apply]; split_ifs
      · rw [norm_one]; exact h1K
      · rw [norm_zero]; exact le_trans zero_le_one h1K
    · refine norm_mul_apply_le T l (le_trans zero_le_one h1K) fun k => ?_
      rcases lt_trichotomy k T with hk | hk | hk
      · rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hk), sub_zero, norm_mul,
          hVlow k hk l]
        exact mul_le_mul (hUT k hk) (hG k hk l).2 (norm_nonneg _) (le_trans zero_le_one hτ)
      · rw [hk, Matrix.sub_apply, hAl.mul_inv_apply_diag_eq_one hB'l hcB' (fun b => by rw [hd, hB'd]) T,
          Matrix.one_apply_eq, sub_self, zero_mul, norm_zero]
        exact le_trans zero_le_one h1K
      · rw [Matrix.sub_apply, (hAl.mul (hB'l.inv hcB')) T k hk,
          Matrix.one_apply_ne (ne_of_lt hk), sub_zero, zero_mul, norm_zero]
        exact le_trans zero_le_one h1K

end

end Desingularization.SemistableReduction.AdditivePolynomials.TriangularFrameApproximation
