import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.JacobianNorm
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton

open MvPowerSeries

section
variable {P : Type*} [NormedField P] [IsUltrametricDist P] {j : ℕ}

structure NewtonData (F : Fin j → MvPowerSeries (Fin j) P) (M c : ℝ) : Prop where
  restr : ∀ i, IsRestricted (F i)
  M1 : 1 ≤ M
  bd : ∀ i I, ‖coeff I (F i)‖ ≤ M
  c0 : 0 < c
  jac : ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → c ≤ ‖(jacobianMatrix F a).det‖

variable {F : Fin j → MvPowerSeries (Fin j) P} {M c : ℝ}

theorem NewtonData.norm_jacobian_le (h : NewtonData F M c) (a : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1) (i m : Fin j) :
    ‖jacobianMatrix F a i m‖ ≤ M :=
  norm_eval_le (zero_le_one.trans h.M1)
    (fun I => (norm_coeff_pderiv_le m (F i) I).trans (h.bd i _)) a ha

theorem NewtonData.taylor_vector [CompleteSpace P] (h : NewtonData F M c) (a b : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1)
    (hb : ∀ m, ‖b m‖ ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ m, ‖b m - a m‖ ≤ δ) (i : Fin j) :
    ‖coordinateValuation F b i - coordinateValuation F a i‖ ≤ M * δ ∧
    ‖coordinateValuation F b i - coordinateValuation F a i - (jacobianMatrix F a).mulVec (b - a) i‖ ≤ M * δ ^ 2 := by
  have := taylor_expansion (h.restr i) (zero_le_one.trans h.M1) (h.bd i) a b ha hb hδ0 hδ
  refine ⟨this.1, ?_⟩
  convert this.2 using 3 <;> rfl

noncomputable def newtonStep (F : Fin j → MvPowerSeries (Fin j) P) (a : Fin j → P) : Fin j → P :=
  a - (jacobianMatrix F a)⁻¹.mulVec (coordinateValuation F a)

theorem NewtonData.mul_newtonIterate (h : NewtonData F M c) (a : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1) :
    (jacobianMatrix F a).mulVec (newtonStep F a - a) = -coordinateValuation F a := by
  have hu : IsUnit (jacobianMatrix F a).det := by
    rw [isUnit_iff_ne_zero]; intro h0
    have := h.jac a ha; rw [h0, norm_zero] at this; linarith [h.c0]
  simp only [newtonStep, sub_sub_cancel_left, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

theorem NewtonData.newtonIterate_spec [CompleteSpace P] (h : NewtonData F M c) (a : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1)
    {η : ℝ} (hη0 : 0 ≤ η) (hval : ∀ i, ‖coordinateValuation F a i‖ ≤ η) (hLη : M ^ j / c * η ≤ 1) :
    (∀ m, ‖newtonStep F a m - a m‖ ≤ M ^ j / c * η) ∧ (∀ m, ‖newtonStep F a m‖ ≤ 1) ∧
    ∀ i, ‖coordinateValuation F (newtonStep F a) i‖ ≤ M * (M ^ j / c * η) ^ 2 := by
  have hmul := h.mul_newtonIterate a ha
  have h1 : ∀ m, ‖newtonStep F a m - a m‖ ≤ M ^ j / c * η := by
    intro m
    have := norm_inv_le (jacobianMatrix F a) h.M1 h.c0 (h.norm_jacobian_le a ha) (h.jac a ha) (newtonStep F a - a) hη0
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
  have := (h.taylor_vector a (newtonStep F a) ha h2 hL h1 i).2
  rw [hmul, Pi.neg_apply, sub_neg_eq_add, sub_add_cancel] at this
  exact this

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton
