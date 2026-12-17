import Mathlib
import Foliation.AllRanks.Local.Slicing.NormalizationInIntermediateField
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank
import Foliation.Algebra.UnramifiedOverNormalEtale
import Foliation.Algebra.InertiaFieldCriterion
import Foliation.Curves.GlobalStep.CotangentNilpotenceSubalgebra

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing Polynomial

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

theorem inv_not_mem_localizationAt_of_mem_prime (S : Subalgebra k E) (P : Ideal S) [hP : P.IsPrime] {c : S} (hc : c ∈ P) (hc0 : (c : E) ≠ 0) :
    (c : E)⁻¹ ∉ localizationAt S P := by
  intro h
  obtain ⟨a, b, hb, hab⟩ := (mem_localizationAt_iff S P hP _).1 h
  have hb0 := coe_ne_zero_of_not_mem_prime S P hP hb
  have e : (b : E) = (c : E) * a := by
    field_simp at hab
    exact hab
  have : b = c * a := Subtype.ext (by rw [Subalgebra.coe_mul]; exact e)
  exact hb (this ▸ P.mul_mem_right a hc)

theorem inertia_trivial_of_kummer {K : IntermediateField k E} (F1 : IntermediateField K E) (K3N : IntermediateField F1 E)
    {m r : ℕ} (hm : 0 < m) (ups : Fin r → E) (hu3 : ∀ j, ups j ∈ K3N) (hupsF : ∀ j, ups j ^ m ∈ F1)
    (hgen : ∀ x ∈ K3N, x ∈ IntermediateField.adjoin F1 (Set.range ups))
    (B : Subalgebra k E) [IsLocalRing B] (hB : ∀ j, ups j ∈ B ∧ (ups j)⁻¹ ∈ B ∧ ups j ≠ 0)
    (σ : K3N ≃ₐ[F1] K3N) (hσB : ∀ j, ((σ ⟨ups j, hu3 j⟩ : K3N) : E) ∈ B)
    (h : ∀ j, (⟨((σ ⟨ups j, hu3 j⟩ : K3N) : E) - ups j, sub_mem (hσB j) (hB j).1⟩ : B) ∈ maximalIdeal B) :
    σ = 1 := by
  have hfix : ∀ j, σ ⟨ups j, hu3 j⟩ = ⟨ups j, hu3 j⟩ := by
    intro j
    obtain ⟨hu1, hui, hu0⟩ := hB j
    have hσm : ((σ ⟨ups j, hu3 j⟩ : K3N) : E) ^ m = ups j ^ m := by
      have e1 : (⟨ups j, hu3 j⟩ : K3N) ^ m = algebraMap F1 K3N ⟨ups j ^ m, hupsF j⟩ := Subtype.ext (by
        show (ups j) ^ m = ups j ^ m; rfl)
      have e2 : (σ ⟨ups j, hu3 j⟩) ^ m = algebraMap F1 K3N ⟨ups j ^ m, hupsF j⟩ := by
        rw [← _root_.map_pow, e1, AlgEquiv.commutes]
      calc ((σ ⟨ups j, hu3 j⟩ : K3N) : E) ^ m = (((σ ⟨ups j, hu3 j⟩) ^ m : K3N) : E) := rfl
        _ = ((algebraMap F1 K3N ⟨ups j ^ m, hupsF j⟩ : K3N) : E) := by rw [e2]
        _ = ups j ^ m := rfl
    set ω : E := ((σ ⟨ups j, hu3 j⟩ : K3N) : E) * (ups j)⁻¹ with hωdef
    have hωm : ω ^ m = 1 := by
      rw [hωdef, mul_pow, hσm, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hu0)]
    have hωB : ω ∈ B := B.mul_mem (hσB j) hui
    let ωB : B := ⟨ω, hωB⟩
    have hω1 : ωB - 1 ∈ maximalIdeal B := by
      have e : ωB - 1 = (⟨((σ ⟨ups j, hu3 j⟩ : K3N) : E) - ups j, sub_mem (hσB j) hu1⟩ : B) * ⟨(ups j)⁻¹, hui⟩ := by
        apply Subtype.ext
        show ω - 1 = (((σ ⟨ups j, hu3 j⟩ : K3N) : E) - ups j) * (ups j)⁻¹
        rw [hωdef, sub_mul, mul_inv_cancel₀ hu0]
      rw [e]; exact Ideal.mul_mem_right _ _ (h j)
    by_contra hne
    have hω : ω ≠ 1 := by
      intro h1
      apply hne
      apply Subtype.ext
      have := congrArg (· * ups j) h1
      simp only [hωdef, one_mul, mul_assoc, inv_mul_cancel₀ hu0, mul_one] at this
      exact this
    have hsum : ∑ i ∈ Finset.range m, ωB ^ i = 0 := by
      apply Subtype.ext
      show B.val (∑ i ∈ Finset.range m, ωB ^ i) = B.val 0
      rw [_root_.map_sum, _root_.map_zero]
      simp only [_root_.map_pow]
      show ∑ i ∈ Finset.range m, ω ^ i = 0
      rw [geom_sum_eq hω, hωm, sub_self, zero_div]
    have hmem : ∀ i, (1 - ωB ^ i) ∈ maximalIdeal B := fun i => by
      have e : 1 - ωB ^ i = -((∑ k ∈ Finset.range i, ωB ^ k) * (ωB - 1)) := by rw [geom_sum_mul]; ring
      rw [e]; exact neg_mem (Ideal.mul_mem_left _ _ hω1)
    have hmB : (m : B) ∈ maximalIdeal B := by
      have e : (m : B) = ∑ i ∈ Finset.range m, (1 - ωB ^ i) := by
        rw [Finset.sum_sub_distrib, hsum, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [e]; exact Ideal.sum_mem _ fun i _ => hmem i
    have hunit : IsUnit (m : B) := by
      have : (m : B) = algebraMap k B (m : k) := by simp
      rw [this]
      exact (IsUnit.mk0 (m : k) (Nat.cast_ne_zero.2 hm.ne')).map (algebraMap k B)
    exact (mem_maximalIdeal _).1 hmB hunit
  let u : Fin r → K3N := fun j => ⟨ups j, hu3 j⟩
  let Fx : IntermediateField F1 K3N :=
    { carrier := {x | σ x = x}
      mul_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq, _root_.map_mul] at *; rw [ha, hb]
      one_mem' := _root_.map_one σ
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq, _root_.map_add] at *; rw [ha, hb]
      zero_mem' := _root_.map_zero σ
      algebraMap_mem' := fun c => σ.commutes c
      inv_mem' := fun x hx => by simp only [Set.mem_setOf_eq, map_inv₀] at *; rw [hx] }
  have hle : IntermediateField.adjoin F1 (Set.range u) ≤ Fx := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact hfix j
  have hmap : (IntermediateField.adjoin F1 (Set.range u)).map K3N.val =
      IntermediateField.adjoin F1 (Set.range ups) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
  ext x
  have hx : (x : E) ∈ (IntermediateField.adjoin F1 (Set.range u)).map K3N.val := by
    rw [hmap]; exact hgen x x.2
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 hx
  have : y = x := Subtype.ext hyx
  rw [this] at hy
  have hx' : σ x = x := hle hy
  rw [hx']; rfl

end Foliation.AllRanks.Local.Slicing
