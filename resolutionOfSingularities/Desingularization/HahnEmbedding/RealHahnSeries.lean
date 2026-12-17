import Desingularization.HahnEmbedding.GradedTrivialAutomorphisms

open Set

namespace Desingularization.AbsorbingWords

def RealHahnSeries (κ : Type*) [Field κ] := HahnSeries ℝ κ

variable {κ : Type*} [Field κ]

noncomputable instance instFieldRealHahnSeries : Field (RealHahnSeries κ) := inferInstanceAs (Field (HahnSeries ℝ κ))

def RealHahnSeries.coeff (x : RealHahnSeries κ) (γ : ℝ) : κ := HahnSeries.coeff (show HahnSeries ℝ κ from x) γ

def RealHahnSeries.toHahnSeries (x : RealHahnSeries κ) : HahnSeries ℝ κ := x

noncomputable def RealHahnSeries.order (x : RealHahnSeries κ) : ℝ := HahnSeries.order (show HahnSeries ℝ κ from x)

@[ext] theorem RealHahnSeries.ext {x y : RealHahnSeries κ} (h : ∀ γ, x.coeff γ = y.coeff γ) : x = y :=
  HahnSeries.ext (funext h)

@[simp] theorem RealHahnSeries.coeff_zero (γ : ℝ) : (0 : RealHahnSeries κ).coeff γ = 0 := rfl

@[simp] theorem RealHahnSeries.coeff_add (x y : RealHahnSeries κ) (γ : ℝ) : (x + y).coeff γ = x.coeff γ + y.coeff γ :=
  HahnSeries.coeff_add (x := x.toHahnSeries) (y := y.toHahnSeries)

@[simp] theorem RealHahnSeries.coeff_sub (x y : RealHahnSeries κ) (γ : ℝ) : (x - y).coeff γ = x.coeff γ - y.coeff γ :=
  HahnSeries.coeff_sub (x := x.toHahnSeries) (y := y.toHahnSeries)

@[simp] theorem RealHahnSeries.coeff_neg (x : RealHahnSeries κ) (γ : ℝ) : (-x).coeff γ = -x.coeff γ :=
  HahnSeries.coeff_neg (x := x.toHahnSeries)

theorem RealHahnSeries.isPWO_support_coeff (x : RealHahnSeries κ) : (Function.support x.coeff).IsPWO :=
  HahnSeries.isPWO_support' x.toHahnSeries

theorem RealHahnSeries.isWF_support_coeff (x : RealHahnSeries κ) : (Function.support x.coeff).IsWF := x.isPWO_support_coeff.isWF

def RealHahnSeries.mk (f : ℝ → κ) (hf : (Function.support f).IsWF) : RealHahnSeries κ :=
  (⟨f, hf.isPWO⟩ : HahnSeries ℝ κ)

@[simp] theorem RealHahnSeries.coeff_mk (f : ℝ → κ) (hf : (Function.support f).IsWF) (γ : ℝ) :
    (RealHahnSeries.mk f hf).coeff γ = f γ := rfl

theorem RealHahnSeries.order_mul {x y : RealHahnSeries κ} (hx : x ≠ 0) (hy : y ≠ 0) : (x * y).order = x.order + y.order :=
  HahnSeries.order_mul (x := x.toHahnSeries) (y := y.toHahnSeries) hx hy

theorem RealHahnSeries.le_order_iff {x : RealHahnSeries κ} (hx : x ≠ 0) {γ : ℝ} :
    γ ≤ x.order ↔ ∀ δ < γ, x.coeff δ = 0 := HahnSeries.le_order_iff_forall (x := x.toHahnSeries) hx

theorem RealHahnSeries.coeff_order_ne_zero {x : RealHahnSeries κ} (hx : x ≠ 0) : x.coeff x.order ≠ 0 :=
  fun h => hx ((HahnSeries.coeff_order_eq_zero (x := x.toHahnSeries)).1 h)

theorem RealHahnSeries.coeff_eq_zero_of_lt_order {x : RealHahnSeries κ} {γ : ℝ} (h : γ < x.order) : x.coeff γ = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order (x := x.toHahnSeries) h

theorem RealHahnSeries.lt_order_iff {x : RealHahnSeries κ} (hx : x ≠ 0) {γ : ℝ} :
    γ < x.order ↔ ∀ δ ≤ γ, x.coeff δ = 0 :=
  ⟨fun h _ hδ => RealHahnSeries.coeff_eq_zero_of_lt_order (hδ.trans_lt h),
    fun h => not_le.1 fun h' => RealHahnSeries.coeff_order_ne_zero hx (h _ h')⟩

namespace HahnSeriesApproximation

open Classical in
theorem ite_exp_neg_order_add_le_max (x y : RealHahnSeries κ) :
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

end HahnSeriesApproximation

open Classical in
noncomputable def RealHahnSeries.absoluteValue : AbsoluteValue (RealHahnSeries κ) ℝ where
  toFun x := if x = 0 then 0 else Real.exp (-(HahnSeries.order (show HahnSeries ℝ κ from x)))
  map_mul' := fun x y => by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    rw [if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy), ← Real.exp_add, ← neg_add]
    exact congrArg (fun r => Real.exp (-r)) (RealHahnSeries.order_mul hx hy)
  nonneg' := fun x => by
    dsimp only
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  eq_zero' := fun x => by
    by_cases hx : x = 0 <;> simp [hx]
  add_le' := fun x y => (HahnSeriesApproximation.ite_exp_neg_order_add_le_max x y).trans (max_le_add_of_nonneg
    (by split_ifs; exacts [le_rfl, (Real.exp_pos _).le])
    (by split_ifs; exacts [le_rfl, (Real.exp_pos _).le]))

noncomputable instance instNormedFieldRealHahnSeries : NormedField (RealHahnSeries κ) := (RealHahnSeries.absoluteValue (κ := κ)).toNormedField

open Classical in
theorem RealHahnSeries.norm_def (x : RealHahnSeries κ) : ‖x‖ = if x = 0 then 0 else Real.exp (-x.order) := rfl

theorem RealHahnSeries.norm_of_ne_zero {x : RealHahnSeries κ} (hx : x ≠ 0) : ‖x‖ = Real.exp (-x.order) := by
  rw [RealHahnSeries.norm_def, if_neg hx]

instance instIsUltrametricDistRealHahnSeries : IsUltrametricDist (RealHahnSeries κ) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm HahnSeriesApproximation.ite_exp_neg_order_add_le_max

theorem RealHahnSeries.norm_le_exp_neg_iff {x : RealHahnSeries κ} {γ : ℝ} :
    ‖x‖ ≤ Real.exp (-γ) ↔ ∀ δ < γ, x.coeff δ = 0 := by
  by_cases hx : x = 0
  · simp [hx, (Real.exp_pos _).le]
  · rw [RealHahnSeries.norm_of_ne_zero hx, Real.exp_le_exp, neg_le_neg_iff, RealHahnSeries.le_order_iff hx]

theorem RealHahnSeries.norm_lt_exp_neg_iff {x : RealHahnSeries κ} {γ : ℝ} :
    ‖x‖ < Real.exp (-γ) ↔ ∀ δ ≤ γ, x.coeff δ = 0 := by
  by_cases hx : x = 0
  · simp [hx, Real.exp_pos]
  · rw [RealHahnSeries.norm_of_ne_zero hx, Real.exp_lt_exp, neg_lt_neg_iff, RealHahnSeries.lt_order_iff hx]

theorem RealHahnSeries.exp_neg_le_norm_of_coeff_ne_zero {x : RealHahnSeries κ} {γ : ℝ} (h : x.coeff γ ≠ 0) :
    Real.exp (-γ) ≤ ‖x‖ := not_lt.1 fun h' => h (RealHahnSeries.norm_lt_exp_neg_iff.1 h' γ le_rfl)

theorem RealHahnSeries.norm_le_one_iff {x : RealHahnSeries κ} : ‖x‖ ≤ 1 ↔ ∀ δ < 0, x.coeff δ = 0 := by
  rw [← RealHahnSeries.norm_le_exp_neg_iff, neg_zero, Real.exp_zero]

theorem RealHahnSeries.norm_lt_one_iff {x : RealHahnSeries κ} : ‖x‖ < 1 ↔ ∀ δ ≤ 0, x.coeff δ = 0 := by
  rw [← RealHahnSeries.norm_lt_exp_neg_iff, neg_zero, Real.exp_zero]

theorem RealHahnSeries.norm_le_norm_of_support_subset {κ' : Type*} [Field κ'] {x : RealHahnSeries κ} {y : RealHahnSeries κ'}
    (h : ∀ γ, y.coeff γ = 0 → x.coeff γ = 0) : ‖x‖ ≤ ‖y‖ := by
  by_cases hy : y = 0
  · have : x = 0 := RealHahnSeries.ext fun γ => h γ (by simp [hy])
    simp [this]
  · rw [RealHahnSeries.norm_of_ne_zero hy, RealHahnSeries.norm_le_exp_neg_iff]
    exact fun δ hδ => h δ (RealHahnSeries.coeff_eq_zero_of_lt_order hδ)

noncomputable def RealHahnSeries.single (γ : ℝ) (a : κ) : RealHahnSeries κ := (HahnSeries.single γ a : HahnSeries ℝ κ)

@[simp] theorem RealHahnSeries.coeff_single_same (γ : ℝ) (a : κ) : (RealHahnSeries.single γ a).coeff γ = a :=
  HahnSeries.coeff_single_same γ a

theorem RealHahnSeries.coeff_single_of_ne {γ δ : ℝ} (h : δ ≠ γ) (a : κ) : (RealHahnSeries.single γ a).coeff δ = 0 :=
  HahnSeries.coeff_single_of_ne h

theorem RealHahnSeries.norm_single_of_ne_zero (γ : ℝ) {a : κ} (ha : a ≠ 0) : ‖RealHahnSeries.single γ a‖ = Real.exp (-γ) :=
  le_antisymm (RealHahnSeries.norm_le_exp_neg_iff.2 fun _ h => RealHahnSeries.coeff_single_of_ne h.ne a)
    (RealHahnSeries.exp_neg_le_norm_of_coeff_ne_zero (by simpa using ha))

theorem RealHahnSeries.exists_norm_eq_of_pos {r : ℝ} (hr : 0 < r) : ∃ x : RealHahnSeries κ, ‖x‖ = r :=
  ⟨RealHahnSeries.single (-Real.log r) 1, by rw [RealHahnSeries.norm_single_of_ne_zero _ one_ne_zero, neg_neg, Real.exp_log hr]⟩

noncomputable def RealHahnSeries.C : κ →+* RealHahnSeries κ := (HahnSeries.C : κ →+* HahnSeries ℝ κ)

theorem RealHahnSeries.C_eq_single_zero (a : κ) : RealHahnSeries.C a = RealHahnSeries.single 0 a := rfl

@[simp] theorem RealHahnSeries.coeff_C_zero (a : κ) : (RealHahnSeries.C a).coeff 0 = a := RealHahnSeries.coeff_single_same 0 a

theorem RealHahnSeries.coeff_C_of_ne_zero {δ : ℝ} (h : δ ≠ 0) (a : κ) : (RealHahnSeries.C a).coeff δ = 0 :=
  RealHahnSeries.coeff_single_of_ne h a

theorem RealHahnSeries.norm_C_of_ne_zero {a : κ} (ha : a ≠ 0) : ‖RealHahnSeries.C a‖ = 1 := by
  rw [RealHahnSeries.C_eq_single_zero, RealHahnSeries.norm_single_of_ne_zero _ ha, neg_zero, Real.exp_zero]

theorem RealHahnSeries.norm_C_le_one (a : κ) : ‖RealHahnSeries.C a‖ ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (RealHahnSeries.norm_C_of_ne_zero ha).le

noncomputable def RealHahnSeries.map {κ' : Type*} [Field κ'] (f : κ →+* κ') : RealHahnSeries κ →+* RealHahnSeries κ' where
  toFun x := (HahnSeries.map x.toHahnSeries f : HahnSeries ℝ κ')
  map_one' := by
    have := HahnSeries.map_C (Γ := ℝ) (1 : κ) f
    rw [map_one, map_one, map_one] at this
    exact this
  map_mul' x y := HahnSeries.map_mul (x := x.toHahnSeries) (y := y.toHahnSeries) (f : κ →ₙ+* κ')
  map_zero' := RealHahnSeries.ext fun _ => map_zero f
  map_add' x y := HahnSeries.map_add (x := x.toHahnSeries) (y := y.toHahnSeries) (f : κ →+ κ')

@[simp] theorem RealHahnSeries.coeff_map {κ' : Type*} [Field κ'] (f : κ →+* κ') (x : RealHahnSeries κ) (γ : ℝ) :
    (RealHahnSeries.map f x).coeff γ = f (x.coeff γ) := rfl

@[simp] theorem RealHahnSeries.map_C {κ' : Type*} [Field κ'] (f : κ →+* κ') (a : κ) :
    RealHahnSeries.map f (RealHahnSeries.C a) = RealHahnSeries.C (f a) := HahnSeries.map_C (Γ := ℝ) a f

@[simp] theorem RealHahnSeries.norm_map {κ' : Type*} [Field κ'] (f : κ →+* κ') (x : RealHahnSeries κ) :
    ‖RealHahnSeries.map f x‖ = ‖x‖ :=
  le_antisymm (RealHahnSeries.norm_le_norm_of_support_subset fun γ h => by simp [h])
    (RealHahnSeries.norm_le_norm_of_support_subset fun γ h => by simpa using h)

noncomputable instance instAlgebraRealHahnSeries (k : Type*) [Field k] [Algebra k κ] : Algebra k (RealHahnSeries κ) :=
  inferInstanceAs (Algebra k (HahnSeries ℝ κ))

theorem RealHahnSeries.algebraMap_eq_C {k : Type*} [Field k] [Algebra k κ] (a : k) :
    algebraMap k (RealHahnSeries κ) a = RealHahnSeries.C (algebraMap k κ a) := by
  change algebraMap k (HahnSeries ℝ κ) a = HahnSeries.C (algebraMap k κ a)
  first
    | rfl
    | (rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C])

noncomputable def RealHahnSeries.coeffAutEquiv (k : Type*) {κ₀ : Type*} [Field k] [Field κ₀] [Algebra k κ₀]
    [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] (σ : κ ≃ₐ[κ₀] κ) : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ where
  toFun := RealHahnSeries.map (σ : κ →+* κ)
  invFun := RealHahnSeries.map (σ.symm : κ →+* κ)
  left_inv x := RealHahnSeries.ext fun γ => σ.symm_apply_apply _
  right_inv x := RealHahnSeries.ext fun γ => σ.apply_symm_apply _
  map_mul' := map_mul _
  map_add' := map_add _
  commutes' a := by
    rw [RealHahnSeries.algebraMap_eq_C, RealHahnSeries.map_C, IsScalarTower.algebraMap_apply k κ₀ κ]
    exact congrArg RealHahnSeries.C (σ.commutes _)

noncomputable def RealHahnSeries.coeffAutHom (k : Type*) {κ₀ : Type*} [Field k] [Field κ₀] [Algebra k κ₀]
    [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] : (κ ≃ₐ[κ₀] κ) →* isometricAut k (RealHahnSeries κ) where
  toFun σ := ⟨RealHahnSeries.coeffAutEquiv k σ, fun x => RealHahnSeries.norm_map _ x⟩
  map_one' := Subtype.ext (AlgEquiv.ext fun _ => RealHahnSeries.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (AlgEquiv.ext fun _ => RealHahnSeries.ext fun _ => rfl)

@[simp] theorem RealHahnSeries.coeffAutHom_apply_coeff (k : Type*) {κ₀ : Type*} [Field k] [Field κ₀] [Algebra k κ₀]
    [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] (σ : κ ≃ₐ[κ₀] κ) (x : RealHahnSeries κ) (γ : ℝ) :
    ((RealHahnSeries.coeffAutHom k σ : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) x).coeff γ = σ (x.coeff γ) := rfl

theorem RealHahnSeries.coeffAutHom_apply_eq_self (k : Type*) {κ₀ : Type*} [Field k] [Field κ₀] [Algebra k κ₀]
    [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] (σ : κ ≃ₐ[κ₀] κ) {x : RealHahnSeries κ}
    (hx : ∀ γ, σ (x.coeff γ) = x.coeff γ) : (RealHahnSeries.coeffAutHom k σ : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) x = x := RealHahnSeries.ext hx

theorem RealHahnSeries.coeffAutHom_comp_of_coeff_mem_range {k K κ₀ : Type*} [Field k] [Field K] [Algebra k K] [Field κ₀]
    [Algebra k κ₀] [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] (P : K →ₐ[k] RealHahnSeries κ)
    (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) (σ : κ ≃ₐ[κ₀] κ) :
    ((RealHahnSeries.coeffAutHom k σ : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) : RealHahnSeries κ →ₐ[k] RealHahnSeries κ).comp P = P :=
  AlgHom.ext fun f => RealHahnSeries.coeffAutHom_apply_eq_self k σ fun γ => by
    obtain ⟨a, ha⟩ := hP f γ
    change σ ((P f).coeff γ) = (P f).coeff γ
    rw [← ha, σ.commutes]

noncomputable def RealHahnSeries.coeffAutHomToStabilizer {k K κ₀ : Type*} [Field k] [Field K] [Algebra k K] [Field κ₀]
    [Algebra k κ₀] [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] (P : K →ₐ[k] RealHahnSeries κ)
    (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) : (κ ≃ₐ[κ₀] κ) →* isometricAutStabilizer P :=
  (RealHahnSeries.coeffAutHom k).codRestrict (isometricAutStabilizer P) fun σ => by
    rw [mem_isometricAutStabilizer, RealHahnSeries.coeffAutHom_comp_of_coeff_mem_range P hP]
    exact SameGraded.refl P

@[simp] theorem RealHahnSeries.coe_coeffAutHomToStabilizer {k K κ₀ : Type*} [Field k] [Field K] [Algebra k K] [Field κ₀]
    [Algebra k κ₀] [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] (P : K →ₐ[k] RealHahnSeries κ)
    (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) (σ : κ ≃ₐ[κ₀] κ) :
    (RealHahnSeries.coeffAutHomToStabilizer P hP σ : isometricAut k (RealHahnSeries κ)) = RealHahnSeries.coeffAutHom k σ := rfl

end Desingularization.AbsorbingWords
