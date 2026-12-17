import Foliation.AllRanks.Global.FieldCriterion.DiscreteValuationRingOfIntegralClosure
import Foliation.AllRanks.Global.Stages.ResolutionInCharts

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Classical

section ValSub

variable {K1 : Type*} [Field K1]

def addValuationIntegers (μ : AddValuation K1 (WithTop ℤ)) : Subring K1 where
  carrier := {x | 0 ≤ μ x}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => le_trans (le_min ha hb) (AddValuation.map_add μ a b)
  mul_mem' := fun {a b} ha hb => by
    show 0 ≤ μ (a * b)
    rw [AddValuation.map_mul]; exact add_nonneg ha hb
  neg_mem' := fun {a} ha => by
    show 0 ≤ μ (-a)
    rw [AddValuation.map_neg]; exact ha

theorem addValuation_inv_eq_neg (μ : AddValuation K1 (WithTop ℤ)) {x : K1} (hx : x ≠ 0) {n : ℤ} (h : μ x = n) :
    μ x⁻¹ = ((-n : ℤ) : WithTop ℤ) := by
  have h1 : μ (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ hx, AddValuation.map_one]
  rw [AddValuation.map_mul, h] at h1
  have hne : μ x⁻¹ ≠ ⊤ := by
    intro ht; rw [ht] at h1; simp at h1
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hne
  rw [← hm] at h1 ⊢
  have : n + m = 0 := by exact_mod_cast h1
  congr 1; omega

theorem addValuation_exists_int_of_ne_zero (μ : AddValuation K1 (WithTop ℤ)) {x : K1} (hx : x ≠ 0) : ∃ n : ℤ, μ x = n := by
  have hne : μ x ≠ ⊤ := by rw [ne_eq, AddValuation.top_iff]; exact hx
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hne
  exact ⟨m, hm.symm⟩

theorem isUnit_addValuationIntegers_of_val_eq_zero (μ : AddValuation K1 (WithTop ℤ)) (x : addValuationIntegers μ) (hx0 : (x : K1) ≠ 0)
    (h : μ x = 0) : IsUnit x := by
  have hinv : (x : K1)⁻¹ ∈ addValuationIntegers μ := by
    show 0 ≤ μ (x : K1)⁻¹
    rw [addValuation_inv_eq_neg μ hx0 (n := 0) (by rw [h]; rfl)]; simp
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
  show (x : K1) * (x : K1)⁻¹ = 1
  exact mul_inv_cancel₀ hx0

theorem addValuationIntegers_isDiscreteValuationRing (μ : AddValuation K1 (WithTop ℤ)) (hsurj : ∀ n : ℤ, ∃ f : K1, μ f = n) :
    IsDiscreteValuationRing (addValuationIntegers μ) := by
  obtain ⟨ϖ, hϖ⟩ := hsurj 1
  have hϖ0 : ϖ ≠ 0 := by intro h; rw [h, AddValuation.map_zero] at hϖ; exact WithTop.top_ne_coe hϖ
  have hϖO : ϖ ∈ addValuationIntegers μ := by show 0 ≤ μ ϖ; rw [hϖ]; exact_mod_cast (zero_le_one : (0 : ℤ) ≤ 1)
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨⟨ϖ, hϖO⟩, ⟨?_, ?_⟩, ?_⟩
  · intro hu
    obtain ⟨v, hv⟩ := hu
    have hvi : ((v⁻¹ : (addValuationIntegers μ)ˣ) : addValuationIntegers μ) * (ϖ : K1) = 1 := by
      have h' : ((v⁻¹ : (addValuationIntegers μ)ˣ) : addValuationIntegers μ) * ⟨ϖ, hϖO⟩ = 1 := by
        rw [← hv]; exact Units.inv_mul v
      exact congrArg Subtype.val h'
    have h0 : 0 ≤ μ (((v⁻¹ : (addValuationIntegers μ)ˣ) : addValuationIntegers μ) : K1) := (v⁻¹ : (addValuationIntegers μ)ˣ).1.2
    have := congrArg μ hvi
    rw [AddValuation.map_mul, AddValuation.map_one, hϖ] at this
    obtain ⟨m, hm⟩ := addValuation_exists_int_of_ne_zero μ (x := (((v⁻¹ : (addValuationIntegers μ)ˣ) : addValuationIntegers μ) : K1)) (by
      intro h; rw [h, zero_mul] at hvi; exact zero_ne_one hvi)
    rw [hm] at this h0
    have e1 : m + 1 = 0 := by exact_mod_cast this
    have e2 : (0 : ℤ) ≤ m := by exact_mod_cast h0
    omega
  · intro a b hab
    have hab' : (ϖ : K1) = (a : K1) * b := by
      have := congrArg (fun z : addValuationIntegers μ => (z : K1)) hab
      simpa using this
    have ha0 : (a : K1) ≠ 0 := by intro h; rw [h, zero_mul] at hab'; exact hϖ0 hab'
    have hb0 : (b : K1) ≠ 0 := by intro h; rw [h, mul_zero] at hab'; exact hϖ0 hab'
    obtain ⟨m1, hm1⟩ := addValuation_exists_int_of_ne_zero μ ha0
    obtain ⟨m2, hm2⟩ := addValuation_exists_int_of_ne_zero μ hb0
    have hs := congrArg μ hab'
    rw [AddValuation.map_mul, hϖ, hm1, hm2] at hs
    have hsum : m1 + m2 = 1 := by exact_mod_cast hs.symm
    have h1 : (0 : ℤ) ≤ m1 := by have := a.2; change 0 ≤ μ (a : K1) at this; rw [hm1] at this; exact_mod_cast this
    have h2 : (0 : ℤ) ≤ m2 := by have := b.2; change 0 ≤ μ (b : K1) at this; rw [hm2] at this; exact_mod_cast this
    rcases (show m1 = 0 ∨ m2 = 0 by omega) with h | h
    · left; exact isUnit_addValuationIntegers_of_val_eq_zero μ a ha0 (by rw [hm1, h]; rfl)
    · right; exact isUnit_addValuationIntegers_of_val_eq_zero μ b hb0 (by rw [hm2, h]; rfl)
  · intro x hx
    have hx0 : (x : K1) ≠ 0 := fun h => hx (Subtype.ext h)
    obtain ⟨m, hm⟩ := addValuation_exists_int_of_ne_zero μ hx0
    have hm0 : (0 : ℤ) ≤ m := by have := x.2; change 0 ≤ μ (x : K1) at this; rw [hm] at this; exact_mod_cast this
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    refine ⟨n, ?_⟩

    have hϖn0 : (ϖ ^ n : K1) ≠ 0 := pow_ne_zero _ hϖ0
    have huO : (x : K1) / ϖ ^ n ∈ addValuationIntegers μ := by
      show 0 ≤ μ ((x : K1) / ϖ ^ n)
      rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow, hm, hϖ]
      simp
    have hu0 : μ ((x : K1) / ϖ ^ n) = 0 := by
      rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow, hm, hϖ]
      simp
    have huU := isUnit_addValuationIntegers_of_val_eq_zero μ ⟨_, huO⟩ (div_ne_zero hx0 hϖn0) hu0
    refine ⟨huU.unit, Subtype.ext ?_⟩
    show (ϖ : K1) ^ n * ((x : K1) / ϖ ^ n) = x
    field_simp

theorem addValuationIntegers_isFractionRing (μ : AddValuation K1 (WithTop ℤ)) :
    @IsFractionRing (addValuationIntegers μ) _ K1 _ (addValuationIntegers μ).subtype.toAlgebra := by
  letI : Algebra (addValuationIntegers μ) K1 := (addValuationIntegers μ).subtype.toAlgebra
  haveI : FaithfulSMul (addValuationIntegers μ) K1 := (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine IsFractionRing.of_field (addValuationIntegers μ) K1 (fun z => ?_)
  by_cases hz : z = 0
  · exact ⟨0, 1, by rw [hz, map_zero, zero_div]⟩
  obtain ⟨m, hm⟩ := addValuation_exists_int_of_ne_zero μ hz
  by_cases h0 : 0 ≤ m
  · refine ⟨⟨z, ?_⟩, 1, ?_⟩
    · show 0 ≤ μ z; rw [hm]; exact_mod_cast h0
    · rw [map_one, div_one]; rfl
  · refine ⟨1, ⟨z⁻¹, ?_⟩, ?_⟩
    · show 0 ≤ μ z⁻¹; rw [addValuation_inv_eq_neg μ hz hm]; exact_mod_cast (by omega : (0 : ℤ) ≤ -m)
    · rw [map_one]; show z = 1 / z⁻¹; rw [one_div, inv_inv]

end ValSub

end Foliation.AllRanks.Global.FieldCriterion
