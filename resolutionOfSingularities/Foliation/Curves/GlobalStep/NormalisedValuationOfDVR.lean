import Mathlib
import Foliation.Statement.LogCanonicalModification

namespace Foliation.Curves.GlobalStep
open Statement.CompleteModels

section Unif
variable {F : Type*} [Field F] (O : Subring F) (π : F)

theorem uniformizer_ne_zero_of_inv_not_mem (hπ' : π⁻¹ ∉ O) : π ≠ 0 := by
  rintro rfl; exact hπ' (by simp)

theorem uniformizer_zpow_mem_of_nonneg (hπ : π ∈ O) {n : ℤ} (hn : 0 ≤ n) : π ^ n ∈ O := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [zpow_natCast]; exact O.pow_mem hπ m

theorem unit_mul_uniformizer_zpow_mem_iff (hπ : π ∈ O) (hπ' : π⁻¹ ∉ O) {u : F} (hu0 : u ≠ 0) (hu : u ∈ O)
    (hu' : u⁻¹ ∈ O) (n : ℤ) : u * π ^ n ∈ O ↔ 0 ≤ n := by
  have hπ0 := uniformizer_ne_zero_of_inv_not_mem O π hπ'
  constructor
  · intro h
    by_contra hn
    rw [not_le] at hn
    have h1 : π ^ n ∈ O := by
      have := O.mul_mem hu' h
      rwa [← mul_assoc, inv_mul_cancel₀ hu0, one_mul] at this
    have h2 : π ^ (-n - 1) ∈ O := uniformizer_zpow_mem_of_nonneg O π hπ (by omega)
    apply hπ'
    have := O.mul_mem h1 h2
    rwa [← zpow_add₀ hπ0, show n + (-n - 1) = -1 by ring, zpow_neg_one] at this
  · intro hn
    exact O.mul_mem hu (uniformizer_zpow_mem_of_nonneg O π hπ hn)

theorem uniformizer_exponent_unique (hπ : π ∈ O) (hπ' : π⁻¹ ∉ O) {u w : F} (hu0 : u ≠ 0) (hu : u ∈ O) (hu' : u⁻¹ ∈ O)
    (hw0 : w ≠ 0) (hw : w ∈ O) (hw' : w⁻¹ ∈ O) {n m : ℤ} (h : u * π ^ n = w * π ^ m) : n = m := by
  have hπ0 := uniformizer_ne_zero_of_inv_not_mem O π hπ'
  have key : ∀ {u w : F} {n m : ℤ}, u ≠ 0 → u ∈ O → u⁻¹ ∈ O → w ≠ 0 → w ∈ O → w⁻¹ ∈ O →
      u * π ^ n = w * π ^ m → 0 ≤ n - m := by
    intro u w n m hu0 hu hu' hw0 hw hw' h
    have e : (w⁻¹ * u) * π ^ (n - m) = 1 := by
      rw [zpow_sub₀ hπ0, mul_assoc, ← mul_div_assoc, h]
      field_simp
    have h1 : (w⁻¹ * u) * π ^ (n - m) ∈ O := by rw [e]; exact O.one_mem
    exact (unit_mul_uniformizer_zpow_mem_iff O π hπ hπ' (mul_ne_zero (inv_ne_zero hw0) hu0) (O.mul_mem hw' hu)
      (by rw [mul_inv, inv_inv]; exact O.mul_mem hw hu') _).1 h1
  have a := key hu0 hu hu' hw0 hw hw' h
  have b := key hw0 hw hw' hu0 hu hu' h.symm
  omega

variable (hrep : ∀ x : F, x ≠ 0 → ∃ n : ℤ, ∃ u : F, u ≠ 0 ∧ u ∈ O ∧ u⁻¹ ∈ O ∧ x = u * π ^ n)

open Classical in
noncomputable def uniformizerOrder (x : F) : WithTop ℤ :=
  if h : x = 0 then ⊤ else ((Classical.choose (hrep x h) : ℤ) : WithTop ℤ)

theorem uniformizerOrder_zero : uniformizerOrder O π hrep 0 = ⊤ := by simp [uniformizerOrder]

theorem uniformizerOrder_eq_of_eq_unit_mul_zpow (hπ : π ∈ O) (hπ' : π⁻¹ ∉ O) {x u : F} (n : ℤ) (hu0 : u ≠ 0) (hu : u ∈ O)
    (hu' : u⁻¹ ∈ O) (hx : x = u * π ^ n) : uniformizerOrder O π hrep x = n := by
  have hπ0 := uniformizer_ne_zero_of_inv_not_mem O π hπ'
  have hx0 : x ≠ 0 := by rw [hx]; exact mul_ne_zero hu0 (zpow_ne_zero _ hπ0)
  simp only [uniformizerOrder, dif_neg hx0]
  obtain ⟨w, hw0, hw, hw', hxw⟩ := Classical.choose_spec (hrep x hx0)
  congr 1
  exact uniformizer_exponent_unique O π hπ hπ' hw0 hw hw' hu0 hu hu' (hxw.symm.trans hx)

theorem le_uniformizerOrder_add_of_le (hπ : π ∈ O) (hπ' : π⁻¹ ∉ O) {x y u w : F} {n m : ℤ} (hnm : n ≤ m)
    (hu0 : u ≠ 0) (hu : u ∈ O) (hu' : u⁻¹ ∈ O) (hw : w ∈ O) (hx : x = u * π ^ n)
    (hy : y = w * π ^ m) (hxy : x + y ≠ 0) : (n : WithTop ℤ) ≤ uniformizerOrder O π hrep (x + y) := by
  have hπ0 := uniformizer_ne_zero_of_inv_not_mem O π hπ'
  set c := u + w * π ^ (m - n) with hc
  have hcO : c ∈ O := O.add_mem hu (O.mul_mem hw (uniformizer_zpow_mem_of_nonneg O π hπ (by omega)))
  have e : x + y = c * π ^ n := by
    rw [hx, hy, hc, add_mul, mul_assoc, ← zpow_add₀ hπ0, sub_add_cancel]
  have hc0 : c ≠ 0 := by rintro h; rw [h, zero_mul] at e; exact hxy e
  obtain ⟨j, v, hv0, hv, hv', hcv⟩ := hrep c hc0
  have hj : 0 ≤ j := (unit_mul_uniformizer_zpow_mem_iff O π hπ hπ' hv0 hv hv' j).1 (hcv ▸ hcO)
  have e2 : x + y = v * π ^ (j + n) := by rw [e, hcv, mul_assoc, ← zpow_add₀ hπ0]
  rw [uniformizerOrder_eq_of_eq_unit_mul_zpow O π hrep hπ hπ' (j + n) hv0 hv hv' e2]
  exact_mod_cast (by omega : n ≤ j + n)

noncomputable def normalisedValuationOfUniformizer (hπ : π ∈ O) (hπ' : π⁻¹ ∉ O) : AddValuation F (WithTop ℤ) :=
  AddValuation.of (uniformizerOrder O π hrep) (uniformizerOrder_zero O π hrep)
    (uniformizerOrder_eq_of_eq_unit_mul_zpow O π hrep hπ hπ' 0 one_ne_zero O.one_mem (by simp) (by simp))
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx; rw [uniformizerOrder_zero, zero_add]; exact min_le_right _ _
      by_cases hy : y = 0
      · subst hy; rw [uniformizerOrder_zero, add_zero]; exact min_le_left _ _
      by_cases hxy : x + y = 0
      · rw [hxy, uniformizerOrder_zero]; exact le_top
      obtain ⟨n, u, hu0, hu, hu', hxu⟩ := hrep x hx
      obtain ⟨m, w, hw0, hw, hw', hyw⟩ := hrep y hy
      rw [uniformizerOrder_eq_of_eq_unit_mul_zpow O π hrep hπ hπ' n hu0 hu hu' hxu, uniformizerOrder_eq_of_eq_unit_mul_zpow O π hrep hπ hπ' m hw0 hw hw' hyw]
      rcases le_total n m with h | h
      · exact (min_le_left _ _).trans (le_uniformizerOrder_add_of_le O π hrep hπ hπ' h hu0 hu hu' hw hxu hyw hxy)
      · rw [add_comm] at hxy ⊢
        exact (min_le_right _ _).trans (le_uniformizerOrder_add_of_le O π hrep hπ hπ' h hw0 hw hw' hu hyw hxu hxy))
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx; rw [zero_mul, uniformizerOrder_zero, top_add]
      by_cases hy : y = 0
      · subst hy; rw [mul_zero, uniformizerOrder_zero, add_top]
      obtain ⟨n, u, hu0, hu, hu', hxu⟩ := hrep x hx
      obtain ⟨m, w, hw0, hw, hw', hyw⟩ := hrep y hy
      rw [uniformizerOrder_eq_of_eq_unit_mul_zpow O π hrep hπ hπ' n hu0 hu hu' hxu, uniformizerOrder_eq_of_eq_unit_mul_zpow O π hrep hπ hπ' m hw0 hw hw' hyw,
        uniformizerOrder_eq_of_eq_unit_mul_zpow O π hrep hπ hπ' (n + m) (mul_ne_zero hu0 hw0) (O.mul_mem hu hw)
          (by rw [mul_inv]; exact O.mul_mem hu' hw')
          (by rw [hxu, hyw, zpow_add₀ (uniformizer_ne_zero_of_inv_not_mem O π hπ')]; ring)]
      rfl)

theorem normalisedValuationOfUniformizer_apply (hπ : π ∈ O) (hπ' : π⁻¹ ∉ O) (x : F) : normalisedValuationOfUniformizer O π hrep hπ hπ' x = uniformizerOrder O π hrep x := rfl

theorem normalisedValuationOfUniformizer_isNormalizedValuationOf (hπ : π ∈ O) (hπ' : π⁻¹ ∉ O) :
    IsNormalizedValuationOf (normalisedValuationOfUniformizer O π hrep hπ hπ') (O : Set F) := by
  have hπ0 := uniformizer_ne_zero_of_inv_not_mem O π hπ'
  refine ⟨?_, fun n => ⟨π ^ n, ?_⟩⟩
  · ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, normalisedValuationOfUniformizer_apply]
    by_cases hx : x = 0
    · subst hx; simp [uniformizerOrder_zero, O.zero_mem]
    obtain ⟨n, u, hu0, hu, hu', hxu⟩ := hrep x hx
    rw [uniformizerOrder_eq_of_eq_unit_mul_zpow O π hrep hπ hπ' n hu0 hu hu' hxu, hxu, unit_mul_uniformizer_zpow_mem_iff O π hπ hπ' hu0 hu hu' n]
    exact_mod_cast Iff.rfl
  · rw [normalisedValuationOfUniformizer_apply, uniformizerOrder_eq_of_eq_unit_mul_zpow O π hrep hπ hπ' n one_ne_zero O.one_mem (by simp) (by simp)]

end Unif

theorem exists_isNormalizedValuationOf_of_isDVR {k F : Type*} [Field k] [Field F] [Algebra k F] (O : Subalgebra k F)
    [IsDiscreteValuationRing O] (hfrac : ∀ x : F, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) :
    ∃ μ : AddValuation F (WithTop ℤ), IsNormalizedValuationOf μ (O : Set F) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hπ : (ϖ : F) ∈ O.toSubring := ϖ.2
  have hπ' : (ϖ : F)⁻¹ ∉ O.toSubring := by
    intro h
    apply hϖ.not_isUnit
    have : (ϖ : F) ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
    exact IsUnit.of_mul_eq_one ⟨_, h⟩ (Subtype.ext (mul_inv_cancel₀ this))
  have hrep : ∀ x : F, x ≠ 0 → ∃ n : ℤ, ∃ u : F, u ≠ 0 ∧ u ∈ O.toSubring ∧ u⁻¹ ∈ O.toSubring ∧
      x = u * (ϖ : F) ^ n := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
    have ha0 : a ≠ 0 := by rintro rfl; simp at hx
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨a, ha⟩ : O)) (fun e => ha0 (congrArg Subtype.val e)) hϖ
    obtain ⟨m, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨b, hb⟩ : O)) (fun e => hb0 (congrArg Subtype.val e)) hϖ
    have ea : a = (u : O) * (ϖ : F) ^ n := by simpa using congrArg Subtype.val hu
    have eb : b = (w : O) * (ϖ : F) ^ m := by simpa using congrArg Subtype.val hw
    have huF : ((u : O) : F) * ((u⁻¹ : Oˣ) : O) = 1 := by
      have h := congrArg Subtype.val u.mul_inv; exact h
    have hwF : ((w : O) : F) * ((w⁻¹ : Oˣ) : O) = 1 := by
      have h := congrArg Subtype.val w.mul_inv; exact h
    have hu0 : ((u : O) : F) ≠ 0 := left_ne_zero_of_mul_eq_one huF
    have hw0 : ((w : O) : F) ≠ 0 := left_ne_zero_of_mul_eq_one hwF
    have hϖ0 : (ϖ : F) ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
    refine ⟨(n : ℤ) - m, ((u : O) : F) * ((w⁻¹ : Oˣ) : O), mul_ne_zero hu0 (right_ne_zero_of_mul_eq_one hwF),
      O.mul_mem (u : O).2 (w⁻¹ : Oˣ).1.2, ?_, ?_⟩
    · rw [mul_inv, inv_eq_of_mul_eq_one_right huF, inv_eq_of_mul_eq_one_left hwF]
      exact O.mul_mem (u⁻¹ : Oˣ).1.2 (w : O).2
    · have hwinv : (((w⁻¹ : Oˣ) : O) : F) = ((w : O) : F)⁻¹ := (inv_eq_of_mul_eq_one_right hwF).symm
      rw [ea, eb, zpow_sub₀ hϖ0, zpow_natCast, zpow_natCast, hwinv]
      field_simp
  exact ⟨normalisedValuationOfUniformizer O.toSubring _ hrep hπ hπ', normalisedValuationOfUniformizer_isNormalizedValuationOf O.toSubring _ hrep hπ hπ'⟩

end Foliation.Curves.GlobalStep
