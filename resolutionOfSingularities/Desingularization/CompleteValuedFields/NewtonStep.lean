import Desingularization.CompleteValuedFields.JacobianMatrixAt

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

open MvPowerSeries

section
variable {P : Type*} [NormedField P] [IsUltrametricDist P] {j : ℕ}

structure NewtonHypotheses (F : Fin j → MvPowerSeries (Fin j) P) (M c : ℝ) : Prop where
  restr : ∀ i, IsRestricted (F i)
  M1 : 1 ≤ M
  bd : ∀ i I, ‖coeff I (F i)‖ ≤ M
  c0 : 0 < c
  jac : ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → c ≤ ‖(jacobianMatrixAt F a).det‖

variable {F : Fin j → MvPowerSeries (Fin j) P} {M c : ℝ}

theorem NewtonHypotheses.norm_jacobianMatrixAt_le (h : NewtonHypotheses F M c) (a : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1) (i m : Fin j) :
    ‖jacobianMatrixAt F a i m‖ ≤ M :=
  norm_evalTsum_le (zero_le_one.trans h.M1)
    (fun I => (norm_coeff_formalPartialDeriv_le m (F i) I).trans (h.bd i _)) a ha

theorem NewtonHypotheses.valueVectorAt_taylor_bound [CompleteSpace P] (h : NewtonHypotheses F M c) (a b : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1)
    (hb : ∀ m, ‖b m‖ ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ m, ‖b m - a m‖ ≤ δ) (i : Fin j) :
    ‖valueVectorAt F b i - valueVectorAt F a i‖ ≤ M * δ ∧
    ‖valueVectorAt F b i - valueVectorAt F a i - (jacobianMatrixAt F a).mulVec (b - a) i‖ ≤ M * δ ^ 2 := by
  have := evalTsum_taylor_bound (h.restr i) (zero_le_one.trans h.M1) (h.bd i) a b ha hb hδ0 hδ
  refine ⟨this.1, ?_⟩
  convert this.2 using 3 <;> rfl

noncomputable def newtonStep (F : Fin j → MvPowerSeries (Fin j) P) (a : Fin j → P) : Fin j → P :=
  a - (jacobianMatrixAt F a)⁻¹.mulVec (valueVectorAt F a)

theorem NewtonHypotheses.jacobianMatrixAt_mulVec_newtonStep_sub (h : NewtonHypotheses F M c) (a : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1) :
    (jacobianMatrixAt F a).mulVec (newtonStep F a - a) = -valueVectorAt F a := by
  have hu : IsUnit (jacobianMatrixAt F a).det := by
    rw [isUnit_iff_ne_zero]; intro h0
    have := h.jac a ha; rw [h0, norm_zero] at this; linarith [h.c0]
  simp only [newtonStep, sub_sub_cancel_left, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

theorem NewtonHypotheses.newtonStep_quadratic_estimate [CompleteSpace P] (h : NewtonHypotheses F M c) (a : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1)
    {η : ℝ} (hη0 : 0 ≤ η) (hval : ∀ i, ‖valueVectorAt F a i‖ ≤ η) (hLη : M ^ j / c * η ≤ 1) :
    (∀ m, ‖newtonStep F a m - a m‖ ≤ M ^ j / c * η) ∧ (∀ m, ‖newtonStep F a m‖ ≤ 1) ∧
    ∀ i, ‖valueVectorAt F (newtonStep F a) i‖ ≤ M * (M ^ j / c * η) ^ 2 := by
  have hmul := h.jacobianMatrixAt_mulVec_newtonStep_sub a ha
  have h1 : ∀ m, ‖newtonStep F a m - a m‖ ≤ M ^ j / c * η := by
    intro m
    have := norm_le_of_norm_mulVec_le (jacobianMatrixAt F a) h.M1 h.c0 (h.norm_jacobianMatrixAt_le a ha) (h.jac a ha) (newtonStep F a - a) hη0
      (fun i => by rw [hmul, Pi.neg_apply, norm_neg]; exact hval i) m
    simpa using this
  have h2 : ∀ m, ‖newtonStep F a m‖ ≤ 1 := by
    intro m
    have e : newtonStep F a m = a m + (newtonStep F a m - a m) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha m) ((h1 m).trans hLη))
  refine ⟨h1, h2, fun i => ?_⟩
  have hL : 0 ≤ M ^ j / c * η :=
    mul_nonneg (div_nonneg (pow_nonneg (zero_le_one.trans h.M1) _) h.c0.le) hη0
  have := (h.valueVectorAt_taylor_bound a (newtonStep F a) ha h2 hL h1 i).2
  rw [hmul, Pi.neg_apply, sub_neg_eq_add, sub_add_cancel] at this
  exact this

end

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros
