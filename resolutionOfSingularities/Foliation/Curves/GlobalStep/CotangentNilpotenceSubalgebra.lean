import Mathlib
import Foliation.Statement.LogCanonicalModelProjective
import Foliation.Curves.GlobalStep.CotangentNilpotence

namespace Foliation.Curves.GlobalStep

open Statement.ProjectiveCoordinates IsLocalRing

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (O : Subalgebra k K)

lemma isUnit_iff_coe_ne_zero_and_inv_mem (t : O) : IsUnit t ↔ (t : K) ≠ 0 ∧ (t : K)⁻¹ ∈ O := by
  constructor
  · rintro ⟨v, rfl⟩
    have h : ((v : O) : K) * (((v⁻¹ : Oˣ) : O) : K) = 1 := by
      exact congrArg Subtype.val v.val_inv
    refine ⟨left_ne_zero_of_mul_eq_one h, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h]
    exact ((v⁻¹ : Oˣ) : O).2
  · rintro ⟨h0, h1⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, h1⟩, Subtype.ext ?_⟩
    change (t : K) * (t : K)⁻¹ = 1
    exact mul_inv_cancel₀ h0

lemma isNonunitIn_iff_mem_maximalIdeal [IsLocalRing O] (t : O) :
    IsNonunitIn (O : Set K) (t : K) ↔ t ∈ maximalIdeal O := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_coe_ne_zero_and_inv_mem]
  unfold IsNonunitIn
  simp only [SetLike.mem_coe]
  tauto

lemma maximalIdealOf_eq_maximalIdeal [IsLocalRing O] : maximalIdealOf k O = maximalIdeal O := by
  unfold maximalIdealOf
  have : {x : O | IsNonunitIn (O : Set K) (x : K)} = (maximalIdeal O : Set O) := by
    ext t; exact isNonunitIn_iff_mem_maximalIdeal O t
  rw [this, Ideal.span_eq]

lemma iterate_coe_of_coe_apply (θ : K → K) (T : O → O) (hT : ∀ z : O, (T z : K) = θ z) (z : O) :
    ∀ n : ℕ, θ^[n] (z : K) = ((T^[n] z : O) : K)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iterate_coe_of_coe_apply θ T hT z n, hT]

lemma isLogCanonicalAt_iff_notInvariantOrNonnilpotentOnCotangent [IsLocalRing O] (θ : K → K) (T : O → O) (hT : ∀ z : O, (T z : K) = θ z) :
    IsLogCanonicalAt k O θ ↔ NotInvariantOrNonnilpotentOnCotangent (maximalIdeal O) T := by
  unfold IsLogCanonicalAt NotInvariantOrNonnilpotentOnCotangent
  rw [maximalIdealOf_eq_maximalIdeal]
  apply or_congr
  · constructor
    · rintro ⟨s, hs, h⟩
      refine ⟨⟨s, hs⟩, ?_⟩
      rw [← isNonunitIn_iff_mem_maximalIdeal, hT]
      exact h
    · rintro ⟨t, h⟩
      refine ⟨t, t.2, ?_⟩
      rw [← hT, isNonunitIn_iff_mem_maximalIdeal]
      exact h
  · apply forall_congr'
    intro n
    constructor
    · rintro ⟨z, hz, h1, h2⟩
      refine ⟨⟨z, hz⟩, (isNonunitIn_iff_mem_maximalIdeal O ⟨z, hz⟩).mp h1, ?_⟩
      rw [iterate_coe_of_coe_apply O θ T hT ⟨z, hz⟩ n] at h2
      intro hm
      exact h2 ⟨_, hm, rfl⟩
    · rintro ⟨t, h1, h2⟩
      refine ⟨t, t.2, (isNonunitIn_iff_mem_maximalIdeal O t).mpr h1, ?_⟩
      rw [iterate_coe_of_coe_apply O θ T hT t n]
      rintro ⟨w, hw, hwe⟩
      exact h2 (Subtype.coe_injective hwe ▸ hw)

def derivationRestrict (θ : Derivation k K K) (hθ : ∀ a ∈ O, θ a ∈ O) : O → O :=
  fun z => ⟨θ z, hθ z z.2⟩

lemma coe_derivationRestrict (θ : Derivation k K K) (hθ : ∀ a ∈ O, θ a ∈ O) (z : O) :
    (derivationRestrict O θ hθ z : K) = θ z := rfl

lemma derivationRestrict_isAdditiveLeibniz (θ : Derivation k K K) (hθ : ∀ a ∈ O, θ a ∈ O) :
    IsAdditiveLeibniz (derivationRestrict O θ hθ) where
  map_add a b := Subtype.ext (by simp [derivationRestrict])
  leibniz a b := Subtype.ext (by simp [derivationRestrict, Derivation.leibniz, smul_eq_mul])

end Foliation.Curves.GlobalStep
