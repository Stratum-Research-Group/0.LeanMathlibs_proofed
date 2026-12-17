import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.DilatationContext
open scoped NNReal
universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

section
variable {k F : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field F] [Algebra k F] (ξ : Subalgebra vk.integer F)

theorem isUnitIn_mul {x y : F} (hx : IsUnitIn ξ x) (hy : IsUnitIn ξ y) : IsUnitIn ξ (x * y) :=
  ⟨ξ.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact ξ.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv {x : F} (hx : IsUnitIn ξ x) : IsUnitIn ξ x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_one : IsUnitIn ξ 1 :=
  ⟨ξ.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.one_mem⟩

def unitsSubgroup : Subgroup Fˣ where
  carrier := {x | IsUnitIn ξ (x : F)}
  mul_mem' {a b} ha hb := by
    show IsUnitIn ξ ((a * b : Fˣ) : F)
    rw [Units.val_mul]; exact isUnitIn_mul ξ ha hb
  one_mem' := by show IsUnitIn ξ ((1 : Fˣ) : F); rw [Units.val_one]; exact isUnitIn_one ξ
  inv_mem' {a} ha := by
    show IsUnitIn ξ ((a⁻¹ : Fˣ) : F)
    rw [Units.val_inv_eq_inv_val]; exact isUnitIn_inv ξ ha

abbrev unitsQuotient := Additive (Fˣ ⧸ unitsSubgroup ξ)

def unitClass (x : Fˣ) : unitsQuotient ξ := Additive.ofMul (QuotientGroup.mk x)

theorem unitClass_mul (x y : Fˣ) : unitClass ξ (x * y) = unitClass ξ x + unitClass ξ y := by
  simp only [unitClass, QuotientGroup.mk_mul, ofMul_mul]

theorem unitClass_one : unitClass ξ 1 = 0 := by simp [unitClass]

theorem unitClass_zpow (x : Fˣ) (n : ℤ) : unitClass ξ (x ^ n) = n • unitClass ξ x := by
  simp only [unitClass, QuotientGroup.mk_zpow, ofMul_zpow]

theorem unitClass_inv (x : Fˣ) : unitClass ξ x⁻¹ = - unitClass ξ x := by
  simp only [unitClass, QuotientGroup.mk_inv, ofMul_inv]

theorem unitClass_prod {ι : Type*} (s : Finset ι) (f : ι → Fˣ) : unitClass ξ (∏ i ∈ s, f i) = ∑ i ∈ s, unitClass ξ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [unitClass_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, unitClass_mul, ih]

theorem unitClass_eq_zero_iff (x : Fˣ) : unitClass ξ x = 0 ↔ IsUnitIn ξ (x : F) := by
  simp only [unitClass, ofMul_eq_zero, QuotientGroup.eq_one_iff]; rfl

theorem unitClass_eq_iff (x y : Fˣ) : unitClass ξ x = unitClass ξ y ↔ IsUnitIn ξ ((x : F) / y) := by
  rw [← sub_eq_zero, sub_eq_add_neg, ← unitClass_inv, ← unitClass_mul, unitClass_eq_zero_iff, Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]

theorem unitClass_surjective (v : unitsQuotient ξ) : ∃ x : Fˣ, unitClass ξ x = v := by
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul v)
  exact ⟨x, by rw [unitClass, hx]; rfl⟩

theorem mem_of_pow_mem_of_integrallyClosed (hN : ∀ x : F, IsIntegral ξ x → x ∈ ξ) {N : ℕ} (hN0 : N ≠ 0) {y : F} (h : y ^ N ∈ ξ) : y ∈ ξ :=
  hN y ⟨Polynomial.X ^ N - Polynomial.C (⟨y ^ N, h⟩ : ξ), Polynomial.monic_X_pow_sub_C _ hN0, by simp⟩

theorem unitClass_eq_zero_of_zsmul_eq_zero (hN : ∀ x : F, IsIntegral ξ x → x ∈ ξ) (n : ℤ) (v : unitsQuotient ξ) (hn : n ≠ 0) (h : n • v = 0) : v = 0 := by
  obtain ⟨x, rfl⟩ := unitClass_surjective ξ v
  rw [← unitClass_zpow, unitClass_eq_zero_iff, Units.val_zpow_eq_zpow_val] at h
  have hN' : n.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn
  have hU : IsUnitIn ξ ((x : F) ^ n.natAbs) := by
    rcases Int.natAbs_eq n with h1 | h1
    · rw [h1, zpow_natCast] at h; exact h
    · rw [h1, zpow_neg, zpow_natCast] at h
      simpa using isUnitIn_inv ξ h
  rw [unitClass_eq_zero_iff]
  refine ⟨mem_of_pow_mem_of_integrallyClosed ξ hN hN' hU.1, x.ne_zero, mem_of_pow_mem_of_integrallyClosed ξ hN hN' ?_⟩
  rw [inv_pow]; exact hU.2.2

end
end Desingularization.SemistableReduction.LevelIdeals.Dilatation
