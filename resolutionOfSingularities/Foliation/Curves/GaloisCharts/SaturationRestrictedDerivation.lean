import Mathlib
import Foliation.Statement.LogCanonicalModification
import Foliation.Curves.GlobalStep.CotangentNilpotence

namespace Foliation.Curves.GaloisCharts

open Statement.CompleteModels IsLocalRing

variable {k L : Type*} [Field k] [Field L] [Algebra k L] (O : Subalgebra k L)

def derivationRestrictSubalgebra (D : Derivation k L L) (hD : ∀ a ∈ O, D a ∈ O) : Derivation k O O where
  toFun z := ⟨D z, hD z z.2⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' r a := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' a b := Subtype.ext (by simp [Derivation.leibniz, smul_eq_mul])

@[simp] lemma derivationRestrictSubalgebra_coe (D : Derivation k L L) (hD : ∀ a ∈ O, D a ∈ O) (z : O) :
    ((derivationRestrictSubalgebra O D hD z : O) : L) = D z := rfl

lemma isUnit_iff_coe_inv_mem (t : O) : IsUnit t ↔ (t : L) ≠ 0 ∧ (t : L)⁻¹ ∈ O := by
  constructor
  · rintro ⟨v, rfl⟩
    have h : ((v : O) : L) * (((v⁻¹ : Oˣ) : O) : L) = 1 := by
      exact congrArg Subtype.val v.val_inv
    refine ⟨left_ne_zero_of_mul_eq_one h, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h]
    exact ((v⁻¹ : Oˣ) : O).2
  · rintro ⟨h0, h1⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, h1⟩, Subtype.ext ?_⟩
    change (t : L) * (t : L)⁻¹ = 1
    exact mul_inv_cancel₀ h0

lemma isNonunitIn_iff_mem_maximalIdeal [IsLocalRing O] (t : O) :
    IsNonunitIn (O : Set L) (t : L) ↔ t ∈ maximalIdeal O := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_coe_inv_mem]
  unfold IsNonunitIn
  simp only [SetLike.mem_coe]
  tauto

lemma maximalIdealOf_eq_maximalIdeal [IsLocalRing O] : maximalIdealOf k O = maximalIdeal O := by
  unfold maximalIdealOf
  have : {x : O | IsNonunitIn (O : Set L) (x : L)} = (maximalIdeal O : Set O) := by
    ext t; exact isNonunitIn_iff_mem_maximalIdeal O t
  rw [this, Ideal.span_eq]

lemma iterate_coe_of_commute (θ : L → L) (T : O → O) (hT : ∀ z : O, (T z : L) = θ z) (z : O) :
    ∀ n : ℕ, θ^[n] (z : L) = ((T^[n] z : O) : L)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iterate_coe_of_commute θ T hT z n, hT]

lemma isLogCanonicalAt_iff_good [IsLocalRing O] (θ : L → L) (T : O → O) (hT : ∀ z : O, (T z : L) = θ z) :
    IsLogCanonicalAt k O θ ↔ GlobalStep.NotInvariantOrNonnilpotentOnCotangent (maximalIdeal O) T := by
  unfold IsLogCanonicalAt GlobalStep.NotInvariantOrNonnilpotentOnCotangent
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
      rw [iterate_coe_of_commute O θ T hT ⟨z, hz⟩ n] at h2
      intro hm
      exact h2 ⟨_, hm, rfl⟩
    · rintro ⟨t, h1, h2⟩
      refine ⟨t, t.2, (isNonunitIn_iff_mem_maximalIdeal O t).mpr h1, ?_⟩
      rw [iterate_coe_of_commute O θ T hT t n]
      rintro ⟨w, hw, hwe⟩
      exact h2 (Subtype.coe_injective hwe ▸ hw)

lemma isAdditiveLeibniz_derivation {R : Type*} [CommRing R] [Algebra k R] (θ : Derivation k R R) : GlobalStep.IsAdditiveLeibniz (⇑θ) where
  map_add a b := map_add θ a b
  leibniz a b := by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

end Foliation.Curves.GaloisCharts
