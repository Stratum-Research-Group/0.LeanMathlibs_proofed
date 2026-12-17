import Mathlib

open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem nnnorm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (x y : ι → Ω) (c : ℝ≥0) (hx : ∀ i, ‖x i‖₊ ≤ 1)
    (hy : ∀ i, ‖y i‖₊ ≤ 1) (hxy : ∀ i, ‖x i - y i‖₊ ≤ c) : ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖₊ ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : x j * ∏ i ∈ s, x i - y j * ∏ i ∈ s, y i =
        x j * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x j - y j) * ∏ i ∈ s, y i := by ring
    rw [e]
    refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [nnnorm_mul]
      calc ‖x j‖₊ * _ ≤ 1 * c := mul_le_mul (hx j) ih bot_le bot_le
        _ = c := one_mul c
    · rw [nnnorm_mul, nnnorm_prod]
      calc _ ≤ c * 1 := mul_le_mul (hxy j) (Finset.prod_le_one' fun i _ => hy i) bot_le bot_le
        _ = c := mul_one c

theorem nnnorm_det_sub_one_le {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n Ω) (c : ℝ≥0) (hc : c ≤ 1)
    (h : ∀ i j, ‖B i j - (1 : Matrix n n Ω) i j‖₊ ≤ c) : ‖B.det - 1‖₊ ≤ c := by
  have h1 : ∀ i j, ‖(1 : Matrix n n Ω) i j‖₊ ≤ 1 := by
    intro i j
    rw [Matrix.one_apply]; split_ifs <;> simp
  have hB : ∀ i j, ‖B i j‖₊ ≤ 1 := by
    intro i j
    have : B i j = (B i j - (1 : Matrix n n Ω) i j) + (1 : Matrix n n Ω) i j := by ring
    rw [this]
    exact (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ((h i j).trans hc) (h1 i j))
  conv_lhs => rw [← Matrix.det_one (n := n) (R := Ω)]
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  apply IsUltrametricDist.nnnorm_sum_le_of_forall_le
  intro π _
  rw [← smul_sub]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
  · rw [hs, one_smul]
    exact nnnorm_prod_sub_prod_le _ _ _ c (fun i => hB _ _) (fun i => h1 _ _) (fun i => h _ _)
  · rw [hs, Units.neg_smul, one_smul, nnnorm_neg]
    exact nnnorm_prod_sub_prod_le _ _ _ c (fun i => hB _ _) (fun i => h1 _ _) (fun i => h _ _)

theorem nnnorm_det_eq_one_of_near_one {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n Ω) (c : ℝ≥0) (hc : c < 1)
    (h : ∀ i j, ‖B i j - (1 : Matrix n n Ω) i j‖₊ ≤ c) : ‖B.det‖₊ = 1 := by
  have h2 := nnnorm_det_sub_one_le B c hc.le h
  have : B.det = (B.det - 1) + 1 := by ring
  rw [this]
  have hlt : ‖B.det - 1‖₊ < ‖(1 : Ω)‖₊ := by rw [nnnorm_one]; exact lt_of_le_of_lt h2 hc
  rw [IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm hlt.ne, max_eq_right hlt.le, nnnorm_one]

theorem norm_eq_of_norm_sub_le_mul {x y : Ω} {θ : ℝ} (hθ : θ < 1) (h : ‖y - x‖ ≤ θ * ‖x‖) : ‖y‖ = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [sub_zero, norm_zero, mul_zero] at h
    rw [norm_zero]; exact le_antisymm h (norm_nonneg _)
  · have hlt : ‖y - x‖ < ‖x‖ := lt_of_le_of_lt h (by nlinarith [norm_pos_iff.2 hx])
    have : y = (y - x) + x := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations
