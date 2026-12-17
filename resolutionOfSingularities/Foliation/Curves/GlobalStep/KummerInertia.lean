import Mathlib

namespace Foliation.Curves.GlobalStep

universe u

open IsLocalRing Finset

theorem eq_one_of_mem_kummer_inertia {k K L : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] (F : IntermediateField K L) {m s : ℕ} (hm : 0 < m) (G : Fin s → K)
    (u : Fin s → L) (hu : ∀ j, u j ^ m = algebraMap K L (G j))
    (hsup : F ⊔ IntermediateField.adjoin K (Set.range u) = ⊤) (B : Subalgebra k L) [IsLocalRing B]
    (hB : ∀ j, u j ∈ B ∧ (u j)⁻¹ ∈ B ∧ u j ≠ 0) (σ : L ≃ₐ[F] L) (hσB : ∀ j, σ (u j) ∈ B)
    (h : ∀ j, (⟨σ (u j) - u j, sub_mem (hσB j) (hB j).1⟩ : B) ∈ maximalIdeal B) : σ = 1 := by
  have hσK : ∀ c : K, σ (algebraMap K L c) = algebraMap K L c := fun c => by
    rw [IsScalarTower.algebraMap_apply K F L]; exact σ.commutes _
  have hfix : ∀ j, σ (u j) = u j := by
    intro j
    obtain ⟨hu1, hui, hu0⟩ := hB j
    set ω : L := σ (u j) * (u j)⁻¹ with hωdef
    have hωm : ω ^ m = 1 := by
      rw [hωdef, mul_pow, ← map_pow, hu j, hσK, ← hu j, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hu0)]
    have hωB : ω ∈ B := B.mul_mem (hσB j) hui
    let ωB : B := ⟨ω, hωB⟩
    have hω1 : ωB - 1 ∈ maximalIdeal B := by
      have e : ωB - 1 = (⟨σ (u j) - u j, sub_mem (hσB j) hu1⟩ : B) * ⟨(u j)⁻¹, hui⟩ := by
        apply Subtype.ext
        show ω - 1 = (σ (u j) - u j) * (u j)⁻¹
        rw [hωdef, sub_mul, mul_inv_cancel₀ hu0]
      rw [e]; exact Ideal.mul_mem_right _ _ (h j)
    by_contra hne
    have hω : ω ≠ 1 := by
      intro h1
      apply hne
      have := congrArg (· * u j) h1
      simp only [hωdef, one_mul, mul_assoc, inv_mul_cancel₀ hu0, mul_one] at this
      exact this
    have hsum : ∑ i ∈ range m, ωB ^ i = 0 := by
      apply Subtype.ext
      show B.val (∑ i ∈ range m, ωB ^ i) = B.val 0
      rw [map_sum, _root_.map_zero]
      simp only [map_pow]
      show ∑ i ∈ range m, ω ^ i = 0
      rw [geom_sum_eq hω, hωm, sub_self, zero_div]
    have hmem : ∀ i, (1 - ωB ^ i) ∈ maximalIdeal B := fun i => by
      have e : 1 - ωB ^ i = -((∑ k ∈ range i, ωB ^ k) * (ωB - 1)) := by rw [geom_sum_mul]; ring
      rw [e]; exact neg_mem (Ideal.mul_mem_left _ _ hω1)
    have hmB : (m : B) ∈ maximalIdeal B := by
      have e : (m : B) = ∑ i ∈ range m, (1 - ωB ^ i) := by
        rw [Finset.sum_sub_distrib, hsum, sub_zero, Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
      rw [e]; exact Ideal.sum_mem _ fun i _ => hmem i
    have hunit : IsUnit (m : B) := by
      have : (m : B) = algebraMap k B (m : k) := by simp
      rw [this]
      exact (IsUnit.mk0 (m : k) (Nat.cast_ne_zero.2 hm.ne')).map (algebraMap k B)
    exact (mem_maximalIdeal _).1 hmB hunit
  let E : IntermediateField K L :=
    { carrier := {x | σ x = x}
      mul_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq, map_mul] at *; rw [ha, hb]
      one_mem' := _root_.map_one σ
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq, map_add] at *; rw [ha, hb]
      zero_mem' := _root_.map_zero σ
      algebraMap_mem' := fun c => hσK c
      inv_mem' := fun x hx => by simp only [Set.mem_setOf_eq, map_inv₀] at *; rw [hx] }
  have hle : F ⊔ IntermediateField.adjoin K (Set.range u) ≤ E := by
    refine _root_.sup_le (fun x hx => σ.commutes ⟨x, hx⟩) ?_
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact hfix j
  rw [hsup] at hle
  ext x
  exact hle (IntermediateField.mem_top (x := x))

end Foliation.Curves.GlobalStep
