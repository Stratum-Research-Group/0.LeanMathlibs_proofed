import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GradedIsometries

open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

def RealHahnSeriesField (κ : Type*) [Field κ] := HahnSeries ℝ κ

variable {κ : Type*} [Field κ]

noncomputable instance instFieldRealHahnSeriesField : Field (RealHahnSeriesField κ) := inferInstanceAs (Field (HahnSeries ℝ κ))

def RealHahnSeriesField.coeff (x : RealHahnSeriesField κ) (γ : ℝ) : κ := HahnSeries.coeff (show HahnSeries ℝ κ from x) γ

def RealHahnSeriesField.toHahnSeries (x : RealHahnSeriesField κ) : HahnSeries ℝ κ := x

noncomputable def RealHahnSeriesField.order (x : RealHahnSeriesField κ) : ℝ := HahnSeries.order (show HahnSeries ℝ κ from x)

@[ext] theorem RealHahnSeriesField.ext {x y : RealHahnSeriesField κ} (h : ∀ γ, x.coeff γ = y.coeff γ) : x = y :=
  HahnSeries.ext (funext h)

@[simp] theorem RealHahnSeriesField.coeff_zero (γ : ℝ) : (0 : RealHahnSeriesField κ).coeff γ = 0 := rfl

@[simp] theorem RealHahnSeriesField.coeff_add (x y : RealHahnSeriesField κ) (γ : ℝ) : (x + y).coeff γ = x.coeff γ + y.coeff γ :=
  HahnSeries.coeff_add (x := x.toHahnSeries) (y := y.toHahnSeries)

@[simp] theorem RealHahnSeriesField.coeff_sub (x y : RealHahnSeriesField κ) (γ : ℝ) : (x - y).coeff γ = x.coeff γ - y.coeff γ :=
  HahnSeries.coeff_sub (x := x.toHahnSeries) (y := y.toHahnSeries)

@[simp] theorem RealHahnSeriesField.coeff_neg (x : RealHahnSeriesField κ) (γ : ℝ) : (-x).coeff γ = -x.coeff γ :=
  HahnSeries.coeff_neg (x := x.toHahnSeries)

theorem RealHahnSeriesField.isPWO_support (x : RealHahnSeriesField κ) : (Function.support x.coeff).IsPWO :=
  HahnSeries.isPWO_support' x.toHahnSeries

theorem RealHahnSeriesField.isWF_support (x : RealHahnSeriesField κ) : (Function.support x.coeff).IsWF := x.isPWO_support.isWF

def RealHahnSeriesField.mk (f : ℝ → κ) (hf : (Function.support f).IsWF) : RealHahnSeriesField κ :=
  (⟨f, hf.isPWO⟩ : HahnSeries ℝ κ)

@[simp] theorem RealHahnSeriesField.coeff_mk (f : ℝ → κ) (hf : (Function.support f).IsWF) (γ : ℝ) :
    (RealHahnSeriesField.mk f hf).coeff γ = f γ := rfl

theorem RealHahnSeriesField.order_mul {x y : RealHahnSeriesField κ} (hx : x ≠ 0) (hy : y ≠ 0) : (x * y).order = x.order + y.order :=
  HahnSeries.order_mul (x := x.toHahnSeries) (y := y.toHahnSeries) hx hy

theorem RealHahnSeriesField.le_order_iff {x : RealHahnSeriesField κ} (hx : x ≠ 0) {γ : ℝ} :
    γ ≤ x.order ↔ ∀ δ < γ, x.coeff δ = 0 := HahnSeries.le_order_iff_forall (x := x.toHahnSeries) hx

theorem RealHahnSeriesField.coeff_order_ne_zero {x : RealHahnSeriesField κ} (hx : x ≠ 0) : x.coeff x.order ≠ 0 :=
  fun h => hx ((HahnSeries.coeff_order_eq_zero (x := x.toHahnSeries)).1 h)

theorem RealHahnSeriesField.coeff_eq_zero_of_lt_order {x : RealHahnSeriesField κ} {γ : ℝ} (h : γ < x.order) : x.coeff γ = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order (x := x.toHahnSeries) h

theorem RealHahnSeriesField.order_le_of_coeff_ne_zero {x : RealHahnSeriesField κ} {γ : ℝ} (h : x.coeff γ ≠ 0) : x.order ≤ γ :=
  not_lt.1 fun h' => h (RealHahnSeriesField.coeff_eq_zero_of_lt_order h')

theorem RealHahnSeriesField.lt_order_iff {x : RealHahnSeriesField κ} (hx : x ≠ 0) {γ : ℝ} :
    γ < x.order ↔ ∀ δ ≤ γ, x.coeff δ = 0 :=
  ⟨fun h _ hδ => RealHahnSeriesField.coeff_eq_zero_of_lt_order (hδ.trans_lt h),
    fun h => not_le.1 fun h' => RealHahnSeriesField.coeff_order_ne_zero hx (h _ h')⟩

namespace SphericallyComplete

open Classical in
theorem ite_exp_neg_order_add_le_max (x y : RealHahnSeriesField κ) :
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
noncomputable def RealHahnSeriesField.absoluteValue : AbsoluteValue (RealHahnSeriesField κ) ℝ where
  toFun x := if x = 0 then 0 else Real.exp (-(HahnSeries.order (show HahnSeries ℝ κ from x)))
  map_mul' := fun x y => by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    rw [if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy), ← Real.exp_add, ← neg_add]
    exact congrArg (fun r => Real.exp (-r)) (RealHahnSeriesField.order_mul hx hy)
  nonneg' := fun x => by
    dsimp only
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  eq_zero' := fun x => by
    by_cases hx : x = 0 <;> simp [hx]
  add_le' := fun x y => (SphericallyComplete.ite_exp_neg_order_add_le_max x y).trans (max_le_add_of_nonneg
    (by split_ifs; exacts [le_rfl, (Real.exp_pos _).le])
    (by split_ifs; exacts [le_rfl, (Real.exp_pos _).le]))

noncomputable instance instNormedFieldRealHahnSeriesField : NormedField (RealHahnSeriesField κ) := (RealHahnSeriesField.absoluteValue (κ := κ)).toNormedField

open Classical in
theorem RealHahnSeriesField.norm_def (x : RealHahnSeriesField κ) : ‖x‖ = if x = 0 then 0 else Real.exp (-x.order) := rfl

theorem RealHahnSeriesField.norm_of_ne_zero {x : RealHahnSeriesField κ} (hx : x ≠ 0) : ‖x‖ = Real.exp (-x.order) := by
  rw [RealHahnSeriesField.norm_def, if_neg hx]

instance instIsUltrametricDistRealHahnSeriesField : IsUltrametricDist (RealHahnSeriesField κ) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm SphericallyComplete.ite_exp_neg_order_add_le_max

theorem RealHahnSeriesField.norm_le_exp_iff {x : RealHahnSeriesField κ} {γ : ℝ} :
    ‖x‖ ≤ Real.exp (-γ) ↔ ∀ δ < γ, x.coeff δ = 0 := by
  by_cases hx : x = 0
  · simp [hx, (Real.exp_pos _).le]
  · rw [RealHahnSeriesField.norm_of_ne_zero hx, Real.exp_le_exp, neg_le_neg_iff, RealHahnSeriesField.le_order_iff hx]

theorem RealHahnSeriesField.norm_lt_exp_iff {x : RealHahnSeriesField κ} {γ : ℝ} :
    ‖x‖ < Real.exp (-γ) ↔ ∀ δ ≤ γ, x.coeff δ = 0 := by
  by_cases hx : x = 0
  · simp [hx, Real.exp_pos]
  · rw [RealHahnSeriesField.norm_of_ne_zero hx, Real.exp_lt_exp, neg_lt_neg_iff, RealHahnSeriesField.lt_order_iff hx]

theorem RealHahnSeriesField.exp_le_norm_of_coeff_ne_zero {x : RealHahnSeriesField κ} {γ : ℝ} (h : x.coeff γ ≠ 0) :
    Real.exp (-γ) ≤ ‖x‖ := not_lt.1 fun h' => h (RealHahnSeriesField.norm_lt_exp_iff.1 h' γ le_rfl)

theorem RealHahnSeriesField.norm_le_one_iff {x : RealHahnSeriesField κ} : ‖x‖ ≤ 1 ↔ ∀ δ < 0, x.coeff δ = 0 := by
  rw [← RealHahnSeriesField.norm_le_exp_iff, neg_zero, Real.exp_zero]

theorem RealHahnSeriesField.norm_lt_one_iff {x : RealHahnSeriesField κ} : ‖x‖ < 1 ↔ ∀ δ ≤ 0, x.coeff δ = 0 := by
  rw [← RealHahnSeriesField.norm_lt_exp_iff, neg_zero, Real.exp_zero]

theorem RealHahnSeriesField.norm_le_norm_of_support_subset {κ' : Type*} [Field κ'] {x : RealHahnSeriesField κ} {y : RealHahnSeriesField κ'}
    (h : ∀ γ, y.coeff γ = 0 → x.coeff γ = 0) : ‖x‖ ≤ ‖y‖ := by
  by_cases hy : y = 0
  · have : x = 0 := RealHahnSeriesField.ext fun γ => h γ (by simp [hy])
    simp [this]
  · rw [RealHahnSeriesField.norm_of_ne_zero hy, RealHahnSeriesField.norm_le_exp_iff]
    exact fun δ hδ => h δ (RealHahnSeriesField.coeff_eq_zero_of_lt_order hδ)

noncomputable def RealHahnSeriesField.single (γ : ℝ) (a : κ) : RealHahnSeriesField κ := (HahnSeries.single γ a : HahnSeries ℝ κ)

@[simp] theorem RealHahnSeriesField.coeff_single_same (γ : ℝ) (a : κ) : (RealHahnSeriesField.single γ a).coeff γ = a :=
  HahnSeries.coeff_single_same γ a

theorem RealHahnSeriesField.coeff_single_of_ne {γ δ : ℝ} (h : δ ≠ γ) (a : κ) : (RealHahnSeriesField.single γ a).coeff δ = 0 :=
  HahnSeries.coeff_single_of_ne h

theorem RealHahnSeriesField.norm_single (γ : ℝ) {a : κ} (ha : a ≠ 0) : ‖RealHahnSeriesField.single γ a‖ = Real.exp (-γ) :=
  le_antisymm (RealHahnSeriesField.norm_le_exp_iff.2 fun _ h => RealHahnSeriesField.coeff_single_of_ne h.ne a)
    (RealHahnSeriesField.exp_le_norm_of_coeff_ne_zero (by simpa using ha))

theorem RealHahnSeriesField.exists_norm_eq {r : ℝ} (hr : 0 < r) : ∃ x : RealHahnSeriesField κ, ‖x‖ = r :=
  ⟨RealHahnSeriesField.single (-Real.log r) 1, by rw [RealHahnSeriesField.norm_single _ one_ne_zero, neg_neg, Real.exp_log hr]⟩

noncomputable def RealHahnSeriesField.C : κ →+* RealHahnSeriesField κ := (HahnSeries.C : κ →+* HahnSeries ℝ κ)

theorem RealHahnSeriesField.C_eq_single_zero (a : κ) : RealHahnSeriesField.C a = RealHahnSeriesField.single 0 a := rfl

@[simp] theorem RealHahnSeriesField.coeff_C_zero (a : κ) : (RealHahnSeriesField.C a).coeff 0 = a := RealHahnSeriesField.coeff_single_same 0 a

theorem RealHahnSeriesField.coeff_C_of_ne {δ : ℝ} (h : δ ≠ 0) (a : κ) : (RealHahnSeriesField.C a).coeff δ = 0 :=
  RealHahnSeriesField.coeff_single_of_ne h a

theorem RealHahnSeriesField.norm_C {a : κ} (ha : a ≠ 0) : ‖RealHahnSeriesField.C a‖ = 1 := by
  rw [RealHahnSeriesField.C_eq_single_zero, RealHahnSeriesField.norm_single _ ha, neg_zero, Real.exp_zero]

theorem RealHahnSeriesField.norm_C_le_one (a : κ) : ‖RealHahnSeriesField.C a‖ ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (RealHahnSeriesField.norm_C ha).le

noncomputable def RealHahnSeriesField.map {κ' : Type*} [Field κ'] (f : κ →+* κ') : RealHahnSeriesField κ →+* RealHahnSeriesField κ' where
  toFun x := (HahnSeries.map x.toHahnSeries f : HahnSeries ℝ κ')
  map_one' := by
    have := HahnSeries.map_C (Γ := ℝ) (1 : κ) f
    rw [map_one, map_one, map_one] at this
    exact this
  map_mul' x y := HahnSeries.map_mul (x := x.toHahnSeries) (y := y.toHahnSeries) (f : κ →ₙ+* κ')
  map_zero' := RealHahnSeriesField.ext fun _ => map_zero f
  map_add' x y := HahnSeries.map_add (x := x.toHahnSeries) (y := y.toHahnSeries) (f : κ →+ κ')

@[simp] theorem RealHahnSeriesField.coeff_map {κ' : Type*} [Field κ'] (f : κ →+* κ') (x : RealHahnSeriesField κ) (γ : ℝ) :
    (RealHahnSeriesField.map f x).coeff γ = f (x.coeff γ) := rfl

@[simp] theorem RealHahnSeriesField.map_C {κ' : Type*} [Field κ'] (f : κ →+* κ') (a : κ) :
    RealHahnSeriesField.map f (RealHahnSeriesField.C a) = RealHahnSeriesField.C (f a) := HahnSeries.map_C (Γ := ℝ) a f

@[simp] theorem RealHahnSeriesField.norm_map {κ' : Type*} [Field κ'] (f : κ →+* κ') (x : RealHahnSeriesField κ) :
    ‖RealHahnSeriesField.map f x‖ = ‖x‖ :=
  le_antisymm (RealHahnSeriesField.norm_le_norm_of_support_subset fun γ h => by simp [h])
    (RealHahnSeriesField.norm_le_norm_of_support_subset fun γ h => by simpa using h)

noncomputable instance instAlgebraRealHahnSeriesField (k : Type*) [Field k] [Algebra k κ] : Algebra k (RealHahnSeriesField κ) :=
  inferInstanceAs (Algebra k (HahnSeries ℝ κ))

theorem RealHahnSeriesField.algebraMap_apply {k : Type*} [Field k] [Algebra k κ] (a : k) :
    algebraMap k (RealHahnSeriesField κ) a = RealHahnSeriesField.C (algebraMap k κ a) := by
  change algebraMap k (HahnSeries ℝ κ) a = HahnSeries.C (algebraMap k κ a)
  first
    | rfl
    | (rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C])

noncomputable def RealHahnSeriesField.coeffActionEquiv (k : Type*) {κ₀ : Type*} [Field k] [Field κ₀] [Algebra k κ₀]
    [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] (σ : κ ≃ₐ[κ₀] κ) : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ where
  toFun := RealHahnSeriesField.map (σ : κ →+* κ)
  invFun := RealHahnSeriesField.map (σ.symm : κ →+* κ)
  left_inv x := RealHahnSeriesField.ext fun γ => σ.symm_apply_apply _
  right_inv x := RealHahnSeriesField.ext fun γ => σ.apply_symm_apply _
  map_mul' := map_mul _
  map_add' := map_add _
  commutes' a := by
    rw [RealHahnSeriesField.algebraMap_apply, RealHahnSeriesField.map_C, IsScalarTower.algebraMap_apply k κ₀ κ]
    exact congrArg RealHahnSeriesField.C (σ.commutes _)

noncomputable def RealHahnSeriesField.coeffAction (k : Type*) {κ₀ : Type*} [Field k] [Field κ₀] [Algebra k κ₀]
    [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] : (κ ≃ₐ[κ₀] κ) →* isometries k (RealHahnSeriesField κ) where
  toFun σ := ⟨RealHahnSeriesField.coeffActionEquiv k σ, fun x => RealHahnSeriesField.norm_map _ x⟩
  map_one' := Subtype.ext (AlgEquiv.ext fun _ => RealHahnSeriesField.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (AlgEquiv.ext fun _ => RealHahnSeriesField.ext fun _ => rfl)

@[simp] theorem RealHahnSeriesField.coeff_coeffAction (k : Type*) {κ₀ : Type*} [Field k] [Field κ₀] [Algebra k κ₀]
    [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] (σ : κ ≃ₐ[κ₀] κ) (x : RealHahnSeriesField κ) (γ : ℝ) :
    ((RealHahnSeriesField.coeffAction k σ : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) x).coeff γ = σ (x.coeff γ) := rfl

theorem RealHahnSeriesField.coeffAction_apply_eq_self (k : Type*) {κ₀ : Type*} [Field k] [Field κ₀] [Algebra k κ₀]
    [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] (σ : κ ≃ₐ[κ₀] κ) {x : RealHahnSeriesField κ}
    (hx : ∀ γ, σ (x.coeff γ) = x.coeff γ) : (RealHahnSeriesField.coeffAction k σ : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) x = x := RealHahnSeriesField.ext hx

theorem RealHahnSeriesField.coeffAction_comp_eq_self {k K κ₀ : Type*} [Field k] [Field K] [Algebra k K] [Field κ₀]
    [Algebra k κ₀] [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] (P : K →ₐ[k] RealHahnSeriesField κ)
    (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) (σ : κ ≃ₐ[κ₀] κ) :
    ((RealHahnSeriesField.coeffAction k σ : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp P = P :=
  AlgHom.ext fun f => RealHahnSeriesField.coeffAction_apply_eq_self k σ fun γ => by
    obtain ⟨a, ha⟩ := hP f γ
    change σ ((P f).coeff γ) = (P f).coeff γ
    rw [← ha, σ.commutes]

noncomputable def RealHahnSeriesField.coeffActionStabilizer {k K κ₀ : Type*} [Field k] [Field K] [Algebra k K] [Field κ₀]
    [Algebra k κ₀] [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] (P : K →ₐ[k] RealHahnSeriesField κ)
    (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) : (κ ≃ₐ[κ₀] κ) →* gradedStabilizer P :=
  (RealHahnSeriesField.coeffAction k).codRestrict (gradedStabilizer P) fun σ => by
    rw [mem_gradedStabilizer, RealHahnSeriesField.coeffAction_comp_eq_self P hP]
    exact HasSameLeadingTerms.refl P

@[simp] theorem RealHahnSeriesField.coe_coeffActionStabilizer {k K κ₀ : Type*} [Field k] [Field K] [Algebra k K] [Field κ₀]
    [Algebra k κ₀] [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] (P : K →ₐ[k] RealHahnSeriesField κ)
    (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) (σ : κ ≃ₐ[κ₀] κ) :
    (RealHahnSeriesField.coeffActionStabilizer P hP σ : isometries k (RealHahnSeriesField κ)) = RealHahnSeriesField.coeffAction k σ := rfl

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
