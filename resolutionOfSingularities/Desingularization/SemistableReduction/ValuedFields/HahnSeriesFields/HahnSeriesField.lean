import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.IsometricAction
open Set

namespace Desingularization.SemistableReduction.RegularModels.GeometricFields

def HahnSeriesField (κ : Type*) [Field κ] := HahnSeries ℝ κ

variable {κ : Type*} [Field κ]

noncomputable instance instFieldHahnSeriesField : Field (HahnSeriesField κ) := inferInstanceAs (Field (HahnSeries ℝ κ))

def HahnSeriesField.coeff (x : HahnSeriesField κ) (γ : ℝ) : κ := HahnSeries.coeff (show HahnSeries ℝ κ from x) γ

def HahnSeriesField.toHahnSeries (x : HahnSeriesField κ) : HahnSeries ℝ κ := x

noncomputable def HahnSeriesField.order (x : HahnSeriesField κ) : ℝ := HahnSeries.order (show HahnSeries ℝ κ from x)

@[ext] theorem HahnSeriesField.ext {x y : HahnSeriesField κ} (h : ∀ γ, x.coeff γ = y.coeff γ) : x = y :=
  HahnSeries.ext (funext h)

@[simp] theorem HahnSeriesField.coeff_zero (γ : ℝ) : (0 : HahnSeriesField κ).coeff γ = 0 := rfl

@[simp] theorem HahnSeriesField.coeff_add (x y : HahnSeriesField κ) (γ : ℝ) : (x + y).coeff γ = x.coeff γ + y.coeff γ :=
  HahnSeries.coeff_add (x := x.toHahnSeries) (y := y.toHahnSeries)

@[simp] theorem HahnSeriesField.coeff_sub (x y : HahnSeriesField κ) (γ : ℝ) : (x - y).coeff γ = x.coeff γ - y.coeff γ :=
  HahnSeries.coeff_sub (x := x.toHahnSeries) (y := y.toHahnSeries)

@[simp] theorem HahnSeriesField.coeff_neg (x : HahnSeriesField κ) (γ : ℝ) : (-x).coeff γ = -x.coeff γ :=
  HahnSeries.coeff_neg (x := x.toHahnSeries)

theorem HahnSeriesField.isPWO_support (x : HahnSeriesField κ) : (Function.support x.coeff).IsPWO :=
  HahnSeries.isPWO_support' x.toHahnSeries

theorem HahnSeriesField.isWF_support (x : HahnSeriesField κ) : (Function.support x.coeff).IsWF := x.isPWO_support.isWF

def HahnSeriesField.mk (f : ℝ → κ) (hf : (Function.support f).IsWF) : HahnSeriesField κ :=
  (⟨f, hf.isPWO⟩ : HahnSeries ℝ κ)

@[simp] theorem HahnSeriesField.coeff_mk (f : ℝ → κ) (hf : (Function.support f).IsWF) (γ : ℝ) :
    (HahnSeriesField.mk f hf).coeff γ = f γ := rfl

theorem HahnSeriesField.order_mul {x y : HahnSeriesField κ} (hx : x ≠ 0) (hy : y ≠ 0) : (x * y).order = x.order + y.order :=
  HahnSeries.order_mul (x := x.toHahnSeries) (y := y.toHahnSeries) hx hy

theorem HahnSeriesField.le_order_iff {x : HahnSeriesField κ} (hx : x ≠ 0) {γ : ℝ} :
    γ ≤ x.order ↔ ∀ δ < γ, x.coeff δ = 0 := HahnSeries.le_order_iff_forall (x := x.toHahnSeries) hx

theorem HahnSeriesField.coeff_order_ne_zero {x : HahnSeriesField κ} (hx : x ≠ 0) : x.coeff x.order ≠ 0 :=
  fun h => hx ((HahnSeries.coeff_order_eq_zero (x := x.toHahnSeries)).1 h)

theorem HahnSeriesField.coeff_eq_zero_of_lt_order {x : HahnSeriesField κ} {γ : ℝ} (h : γ < x.order) : x.coeff γ = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order (x := x.toHahnSeries) h

theorem HahnSeriesField.lt_order_iff {x : HahnSeriesField κ} (hx : x ≠ 0) {γ : ℝ} :
    γ < x.order ↔ ∀ δ ≤ γ, x.coeff δ = 0 :=
  ⟨fun h _ hδ => HahnSeriesField.coeff_eq_zero_of_lt_order (hδ.trans_lt h),
    fun h => not_le.1 fun h' => HahnSeriesField.coeff_order_ne_zero hx (h _ h')⟩

namespace SphericallyComplete

open Classical in
theorem norm_add_le_max (x y : HahnSeriesField κ) :
    (if x + y = 0 then 0 else Real.exp (-(x + y).order)) ≤
      max (if x = 0 then 0 else Real.exp (-x.order)) (if y = 0 then 0 else Real.exp (-y.order)) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [if_neg hx, if_neg hy]
  split_ifs with h
  · exact le_max_of_le_left (Real.exp_pos _).le
  · have := HahnSeries.min_order_le_order_add (x := x.toHahnSeries) (y := y.toHahnSeries) h
    rcases min_le_iff.1 this with h1 | h1
    · exact le_max_of_le_left (Real.exp_le_exp.2 (neg_le_neg h1))
    · exact le_max_of_le_right (Real.exp_le_exp.2 (neg_le_neg h1))

end SphericallyComplete

open Classical in
noncomputable def HahnSeriesField.absoluteValue : AbsoluteValue (HahnSeriesField κ) ℝ where
  toFun x := if x = 0 then 0 else Real.exp (-(HahnSeries.order (show HahnSeries ℝ κ from x)))
  map_mul' := fun x y => by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    rw [if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy), ← Real.exp_add, ← neg_add]
    exact congrArg (fun r => Real.exp (-r)) (HahnSeriesField.order_mul hx hy)
  nonneg' := fun x => by
    dsimp only
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  eq_zero' := fun x => by
    by_cases hx : x = 0 <;> simp [hx]
  add_le' := fun x y => (SphericallyComplete.norm_add_le_max x y).trans (max_le_add_of_nonneg
    (by split_ifs; exacts [le_rfl, (Real.exp_pos _).le])
    (by split_ifs; exacts [le_rfl, (Real.exp_pos _).le]))

noncomputable instance instNormedFieldHahnSeriesField : NormedField (HahnSeriesField κ) := (HahnSeriesField.absoluteValue (κ := κ)).toNormedField

open Classical in
theorem HahnSeriesField.norm_def (x : HahnSeriesField κ) : ‖x‖ = if x = 0 then 0 else Real.exp (-x.order) := rfl

theorem HahnSeriesField.norm_of_ne_zero {x : HahnSeriesField κ} (hx : x ≠ 0) : ‖x‖ = Real.exp (-x.order) := by
  rw [HahnSeriesField.norm_def, if_neg hx]

instance instIsUltrametricDistHahnSeriesField : IsUltrametricDist (HahnSeriesField κ) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm SphericallyComplete.norm_add_le_max

theorem HahnSeriesField.norm_le_exp_iff {x : HahnSeriesField κ} {γ : ℝ} :
    ‖x‖ ≤ Real.exp (-γ) ↔ ∀ δ < γ, x.coeff δ = 0 := by
  by_cases hx : x = 0
  · simp [hx, (Real.exp_pos _).le]
  · rw [HahnSeriesField.norm_of_ne_zero hx, Real.exp_le_exp, neg_le_neg_iff, HahnSeriesField.le_order_iff hx]

theorem HahnSeriesField.norm_lt_exp_iff {x : HahnSeriesField κ} {γ : ℝ} :
    ‖x‖ < Real.exp (-γ) ↔ ∀ δ ≤ γ, x.coeff δ = 0 := by
  by_cases hx : x = 0
  · simp [hx, Real.exp_pos]
  · rw [HahnSeriesField.norm_of_ne_zero hx, Real.exp_lt_exp, neg_lt_neg_iff, HahnSeriesField.lt_order_iff hx]

theorem HahnSeriesField.exp_le_norm_of_coeff_ne_zero {x : HahnSeriesField κ} {γ : ℝ} (h : x.coeff γ ≠ 0) :
    Real.exp (-γ) ≤ ‖x‖ := not_lt.1 fun h' => h (HahnSeriesField.norm_lt_exp_iff.1 h' γ le_rfl)

theorem HahnSeriesField.norm_le_one_iff {x : HahnSeriesField κ} : ‖x‖ ≤ 1 ↔ ∀ δ < 0, x.coeff δ = 0 := by
  rw [← HahnSeriesField.norm_le_exp_iff, neg_zero, Real.exp_zero]

theorem HahnSeriesField.norm_lt_one_iff {x : HahnSeriesField κ} : ‖x‖ < 1 ↔ ∀ δ ≤ 0, x.coeff δ = 0 := by
  rw [← HahnSeriesField.norm_lt_exp_iff, neg_zero, Real.exp_zero]

theorem HahnSeriesField.norm_le_of_support {κ' : Type*} [Field κ'] {x : HahnSeriesField κ} {y : HahnSeriesField κ'}
    (h : ∀ γ, y.coeff γ = 0 → x.coeff γ = 0) : ‖x‖ ≤ ‖y‖ := by
  by_cases hy : y = 0
  · have : x = 0 := HahnSeriesField.ext fun γ => h γ (by simp [hy])
    simp [this]
  · rw [HahnSeriesField.norm_of_ne_zero hy, HahnSeriesField.norm_le_exp_iff]
    exact fun δ hδ => h δ (HahnSeriesField.coeff_eq_zero_of_lt_order hδ)

noncomputable def HahnSeriesField.single (γ : ℝ) (a : κ) : HahnSeriesField κ := (HahnSeries.single γ a : HahnSeries ℝ κ)

@[simp] theorem HahnSeriesField.coeff_single_same (γ : ℝ) (a : κ) : (HahnSeriesField.single γ a).coeff γ = a :=
  HahnSeries.coeff_single_same γ a

theorem HahnSeriesField.coeff_single_of_ne {γ δ : ℝ} (h : δ ≠ γ) (a : κ) : (HahnSeriesField.single γ a).coeff δ = 0 :=
  HahnSeries.coeff_single_of_ne h

theorem HahnSeriesField.norm_single (γ : ℝ) {a : κ} (ha : a ≠ 0) : ‖HahnSeriesField.single γ a‖ = Real.exp (-γ) :=
  le_antisymm (HahnSeriesField.norm_le_exp_iff.2 fun _ h => HahnSeriesField.coeff_single_of_ne h.ne a)
    (HahnSeriesField.exp_le_norm_of_coeff_ne_zero (by simpa using ha))

theorem HahnSeriesField.exists_norm_eq {r : ℝ} (hr : 0 < r) : ∃ x : HahnSeriesField κ, ‖x‖ = r :=
  ⟨HahnSeriesField.single (-Real.log r) 1, by rw [HahnSeriesField.norm_single _ one_ne_zero, neg_neg, Real.exp_log hr]⟩

noncomputable def HahnSeriesField.CoefficientField : κ →+* HahnSeriesField κ := (HahnSeries.C : κ →+* HahnSeries ℝ κ)

theorem HahnSeriesField.C_apply (a : κ) : HahnSeriesField.CoefficientField a = HahnSeriesField.single 0 a := rfl

@[simp] theorem HahnSeriesField.coeff_C_zero (a : κ) : (HahnSeriesField.CoefficientField a).coeff 0 = a := HahnSeriesField.coeff_single_same 0 a

theorem HahnSeriesField.coeff_C_of_ne {δ : ℝ} (h : δ ≠ 0) (a : κ) : (HahnSeriesField.CoefficientField a).coeff δ = 0 :=
  HahnSeriesField.coeff_single_of_ne h a

theorem HahnSeriesField.norm_C {a : κ} (ha : a ≠ 0) : ‖HahnSeriesField.CoefficientField a‖ = 1 := by
  rw [HahnSeriesField.C_apply, HahnSeriesField.norm_single _ ha, neg_zero, Real.exp_zero]

theorem HahnSeriesField.norm_C_le (a : κ) : ‖HahnSeriesField.CoefficientField a‖ ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (HahnSeriesField.norm_C ha).le

noncomputable def HahnSeriesField.map {κ' : Type*} [Field κ'] (f : κ →+* κ') : HahnSeriesField κ →+* HahnSeriesField κ' where
  toFun x := (HahnSeries.map x.toHahnSeries f : HahnSeries ℝ κ')
  map_one' := by
    have := HahnSeries.map_C (Γ := ℝ) (1 : κ) f
    rw [map_one, map_one, map_one] at this
    exact this
  map_mul' x y := HahnSeries.map_mul (x := x.toHahnSeries) (y := y.toHahnSeries) (f : κ →ₙ+* κ')
  map_zero' := HahnSeriesField.ext fun _ => map_zero f
  map_add' x y := HahnSeries.map_add (x := x.toHahnSeries) (y := y.toHahnSeries) (f : κ →+ κ')

@[simp] theorem HahnSeriesField.coeff_map {κ' : Type*} [Field κ'] (f : κ →+* κ') (x : HahnSeriesField κ) (γ : ℝ) :
    (HahnSeriesField.map f x).coeff γ = f (x.coeff γ) := rfl

@[simp] theorem HahnSeriesField.map_C {κ' : Type*} [Field κ'] (f : κ →+* κ') (a : κ) :
    HahnSeriesField.map f (HahnSeriesField.CoefficientField a) = HahnSeriesField.CoefficientField (f a) := HahnSeries.map_C (Γ := ℝ) a f

@[simp] theorem HahnSeriesField.norm_map {κ' : Type*} [Field κ'] (f : κ →+* κ') (x : HahnSeriesField κ) :
    ‖HahnSeriesField.map f x‖ = ‖x‖ :=
  le_antisymm (HahnSeriesField.norm_le_of_support fun γ h => by simp [h])
    (HahnSeriesField.norm_le_of_support fun γ h => by simpa using h)

noncomputable instance instAlgebraHahnSeriesField (k : Type*) [Field k] [Algebra k κ] : Algebra k (HahnSeriesField κ) :=
  inferInstanceAs (Algebra k (HahnSeries ℝ κ))

theorem HahnSeriesField.algebraMap_eq {k : Type*} [Field k] [Algebra k κ] (a : k) :
    algebraMap k (HahnSeriesField κ) a = HahnSeriesField.CoefficientField (algebraMap k κ a) := by
  change algebraMap k (HahnSeries ℝ κ) a = HahnSeries.C (algebraMap k κ a)
  first
    | rfl
    | (rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C])

noncomputable def HahnSeriesField.actionEquiv (k : Type*) {κ₀ : Type*} [Field k] [Field κ₀] [Algebra k κ₀]
    [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] (σ : κ ≃ₐ[κ₀] κ) : HahnSeriesField κ ≃ₐ[k] HahnSeriesField κ where
  toFun := HahnSeriesField.map (σ : κ →+* κ)
  invFun := HahnSeriesField.map (σ.symm : κ →+* κ)
  left_inv x := HahnSeriesField.ext fun γ => σ.symm_apply_apply _
  right_inv x := HahnSeriesField.ext fun γ => σ.apply_symm_apply _
  map_mul' := map_mul _
  map_add' := map_add _
  commutes' a := by
    rw [HahnSeriesField.algebraMap_eq, HahnSeriesField.map_C, IsScalarTower.algebraMap_apply k κ₀ κ]
    exact congrArg HahnSeriesField.CoefficientField (σ.commutes _)

noncomputable def HahnSeriesField.action (k : Type*) {κ₀ : Type*} [Field k] [Field κ₀] [Algebra k κ₀]
    [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] : (κ ≃ₐ[κ₀] κ) →* IsIsometric k (HahnSeriesField κ) where
  toFun σ := ⟨HahnSeriesField.actionEquiv k σ, fun x => HahnSeriesField.norm_map _ x⟩
  map_one' := Subtype.ext (AlgEquiv.ext fun _ => HahnSeriesField.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (AlgEquiv.ext fun _ => HahnSeriesField.ext fun _ => rfl)

@[simp] theorem HahnSeriesField.action_coeff (k : Type*) {κ₀ : Type*} [Field k] [Field κ₀] [Algebra k κ₀]
    [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] (σ : κ ≃ₐ[κ₀] κ) (x : HahnSeriesField κ) (γ : ℝ) :
    ((HahnSeriesField.action k σ : HahnSeriesField κ ≃ₐ[k] HahnSeriesField κ) x).coeff γ = σ (x.coeff γ) := rfl

theorem HahnSeriesField.action_apply (k : Type*) {κ₀ : Type*} [Field k] [Field κ₀] [Algebra k κ₀]
    [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] (σ : κ ≃ₐ[κ₀] κ) {x : HahnSeriesField κ}
    (hx : ∀ γ, σ (x.coeff γ) = x.coeff γ) : (HahnSeriesField.action k σ : HahnSeriesField κ ≃ₐ[k] HahnSeriesField κ) x = x := HahnSeriesField.ext hx

theorem HahnSeriesField.action_comp {k K κ₀ : Type*} [Field k] [Field K] [Algebra k K] [Field κ₀]
    [Algebra k κ₀] [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] (P : K →ₐ[k] HahnSeriesField κ)
    (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) (σ : κ ≃ₐ[κ₀] κ) :
    ((HahnSeriesField.action k σ : HahnSeriesField κ ≃ₐ[k] HahnSeriesField κ) : HahnSeriesField κ →ₐ[k] HahnSeriesField κ).comp P = P :=
  AlgHom.ext fun f => HahnSeriesField.action_apply k σ fun γ => by
    obtain ⟨a, ha⟩ := hP f γ
    change σ ((P f).coeff γ) = (P f).coeff γ
    rw [← ha, σ.commutes]

noncomputable def HahnSeriesField.actionOnPolynomials {k K κ₀ : Type*} [Field k] [Field K] [Algebra k K] [Field κ₀]
    [Algebra k κ₀] [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] (P : K →ₐ[k] HahnSeriesField κ)
    (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) : (κ ≃ₐ[κ₀] κ) →* IsIsometricPolynomial P :=
  (HahnSeriesField.action k).codRestrict (IsIsometricPolynomial P) fun σ => by
    rw [mem_isometrySubgroup, HahnSeriesField.action_comp P hP]
    exact HasSameGradedImage.refl P

@[simp] theorem HahnSeriesField.coe_actionHom {k K κ₀ : Type*} [Field k] [Field K] [Algebra k K] [Field κ₀]
    [Algebra k κ₀] [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] (P : K →ₐ[k] HahnSeriesField κ)
    (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) (σ : κ ≃ₐ[κ₀] κ) :
    (HahnSeriesField.actionOnPolynomials P hP σ : IsIsometric k (HahnSeriesField κ)) = HahnSeriesField.action k σ := rfl

end Desingularization.SemistableReduction.RegularModels.GeometricFields
