import Mathlib
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity

open HahnSeries

variable (κ : Type u) [Field κ]

open Classical in
noncomputable def elementValuation (x : HahnSeries ℝ κ) : ℝ := if x = 0 then 0 else Real.exp (-x.order)

variable {κ}

theorem heightValuation_zero : elementValuation κ 0 = 0 := by classical simp [elementValuation]

theorem heightValuation_of_ne {x : HahnSeries ℝ κ} (hx : x ≠ 0) : elementValuation κ x = Real.exp (-x.order) := by
  classical simp [elementValuation, hx]

theorem heightValuation_nonneg (x : HahnSeries ℝ κ) : 0 ≤ elementValuation κ x := by
  classical unfold elementValuation; split_ifs <;> positivity

theorem heightValuation_eq_zero {x : HahnSeries ℝ κ} : elementValuation κ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    rw [heightValuation_of_ne hx] at h
    exact (Real.exp_pos _).ne' h
  · rintro rfl
    exact heightValuation_zero

theorem heightValuation_mul (x y : HahnSeries ℝ κ) : elementValuation κ (x * y) = elementValuation κ x * elementValuation κ y := by
  by_cases hx : x = 0
  · simp [hx, heightValuation_zero]
  by_cases hy : y = 0
  · simp [hy, heightValuation_zero]
  rw [heightValuation_of_ne hx, heightValuation_of_ne hy, heightValuation_of_ne (mul_ne_zero hx hy),
    order_mul_of_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hx) (leadingCoeff_ne_zero.mpr hy)),
    ← Real.exp_add]
  ring_nf

theorem heightValuation_add_le_max (x y : HahnSeries ℝ κ) : elementValuation κ (x + y) ≤ max (elementValuation κ x) (elementValuation κ y) := by
  by_cases hxy : x + y = 0
  · rw [hxy, heightValuation_zero]
    exact le_max_of_le_left (heightValuation_nonneg x)
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [heightValuation_of_ne hxy, heightValuation_of_ne hx, heightValuation_of_ne hy]
  have h := min_order_le_order_add hxy
  rcases le_total x.order y.order with h' | h'
  · rw [min_eq_left h'] at h
    exact le_max_of_le_left (Real.exp_le_exp.mpr (by linarith))
  · rw [min_eq_right h'] at h
    exact le_max_of_le_right (Real.exp_le_exp.mpr (by linarith))

variable (κ)

noncomputable def elementAbsValue : AbsoluteValue (HahnSeries ℝ κ) ℝ where
  toFun := elementValuation κ
  map_mul' := heightValuation_mul
  nonneg' := heightValuation_nonneg
  eq_zero' _ := heightValuation_eq_zero
  add_le' x y := (heightValuation_add_le_max x y).trans (max_le_add_of_nonneg (heightValuation_nonneg x) (heightValuation_nonneg y))

abbrev initialBound := WithAbs (elementAbsValue κ)

variable {κ}

theorem norm_baseNorm (x : initialBound κ) : ‖x‖ = elementValuation κ x.ofAbs := rfl

instance instIsUltrametricDistInitialBound : IsUltrametricDist (initialBound κ) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    simp only [norm_baseNorm, WithAbs.ofAbs_add]; exact heightValuation_add_le_max _ _

noncomputable def normConstant : κ →+* initialBound κ := (WithAbs.equiv (elementAbsValue κ)).symm.toRingHom.comp HahnSeries.C

theorem coeffNorm_of_abs (c : κ) : (normConstant c).ofAbs = HahnSeries.C c := rfl

theorem norm_coeffNorm {c : κ} (hc : c ≠ 0) : ‖normConstant c‖ = 1 := by
  rw [norm_baseNorm, coeffNorm_of_abs, heightValuation_of_ne (HahnSeries.C_ne_zero hc), HahnSeries.order_C]; simp

noncomputable def truncationIndex (r : ℝ) : initialBound κ := WithAbs.toAbs (elementAbsValue κ) (HahnSeries.single r 1)

theorem norm_traceNorm (r : ℝ) : ‖(truncationIndex r : initialBound κ)‖ = Real.exp (-r) := by
  rw [norm_baseNorm, truncationIndex, WithAbs.ofAbs_toAbs, heightValuation_of_ne (by simp), HahnSeries.order_single one_ne_zero]

theorem residue_norm (y : initialBound κ) (hy : ‖y‖ ≤ 1) : ‖y - normConstant (y.ofAbs.coeff 0)‖ < 1 := by
  set x := y.ofAbs
  rw [norm_baseNorm] at hy ⊢
  have hsub : (y - normConstant (x.coeff 0)).ofAbs = x - HahnSeries.C (x.coeff 0) := rfl
  rw [hsub]
  set z := x - HahnSeries.C (x.coeff 0) with hzdef
  by_cases hz : z = 0
  · rw [hz, heightValuation_zero]; norm_num
  rw [heightValuation_of_ne hz]
  have hx0 : ∀ i : ℝ, i < 0 → x.coeff i = 0 := by
    intro i hi
    by_cases hx : x = 0
    · simp [hx]
    rw [heightValuation_of_ne hx] at hy
    have : 0 ≤ x.order := by
      have := Real.exp_le_one_iff.mp hy
      linarith
    exact HahnSeries.coeff_eq_zero_of_lt_order (by linarith)
  have hC : (HahnSeries.C (x.coeff 0) : HahnSeries ℝ κ) = HahnSeries.single 0 (x.coeff 0) := rfl
  have hzc : ∀ i : ℝ, i ≤ 0 → z.coeff i = 0 := by
    intro i hi
    rcases hi.lt_or_eq with hi | rfl
    · rw [hzdef, HahnSeries.coeff_sub, hx0 i hi, hC, HahnSeries.coeff_single, if_neg hi.ne, sub_zero]
    · rw [hzdef, HahnSeries.coeff_sub, hC, HahnSeries.coeff_single, if_pos rfl, sub_self]
  have hpos : 0 < z.order := by
    by_contra h
    push_neg at h
    exact hz (HahnSeries.coeff_order_eq_zero.mp (hzc _ h))
  rw [Real.exp_lt_one_iff]; linarith

theorem traceNorm_eq_trace (f : Polynomial κ) (hf : f ≠ 0) : f.eval₂ normConstant (truncationIndex 1 : initialBound κ) ≠ 0 := by
  have key : (Polynomial.eval₂RingHom (normConstant (κ := κ)) (truncationIndex 1)) =
      (WithAbs.equiv (elementAbsValue κ)).symm.toRingHom.comp
        ((HahnSeries.ofPowerSeries ℝ κ).comp (Polynomial.coeToPowerSeries.ringHom)) := by
    apply Polynomial.ringHom_ext
    · intro c; simp [normConstant, HahnSeries.C]
    · simp [truncationIndex, HahnSeries.ofPowerSeries_X]
  have h2 := congrArg (fun φ => φ f) key
  simp only [Polynomial.coe_eval₂RingHom] at h2
  rw [h2]
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    ne_eq, map_eq_zero_iff _ (WithAbs.equiv (elementAbsValue κ)).symm.injective]
  intro h0
  apply hf
  have := HahnSeries.ofPowerSeries_injective (Γ := ℝ) (R := κ) (h0.trans (map_zero _).symm)
  exact Polynomial.coe_eq_zero_iff.mp (by simpa using this)

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
