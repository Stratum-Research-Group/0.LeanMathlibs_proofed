import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.LinearCombination

namespace Together.Embedded.FactorLemma

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

private lemma factorLemma_exists_unit {I J : Ideal R} {f : R} (hf : f ≠ 0) (h : I * J = Ideal.span {f}) :
    ∃ a ∈ I, ∃ b ∈ J, ∃ u : R, IsUnit u ∧ a * b = f * u := by
  by_contra hne
  push Not at hne
  have hle : I * J ≤ Ideal.span {f} * IsLocalRing.maximalIdeal R := by
    rw [Ideal.mul_le]
    intro a ha b hb
    have hab : a * b ∈ Ideal.span {f} := h ▸ Ideal.mul_mem_mul ha hb
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hab
    have hrm : r ∈ IsLocalRing.maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact hne a ha b hb r hu (by rw [← hr, mul_comm])
    rw [← hr, mul_comm r f]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self f) hrm
  have hfm : f ∈ Ideal.span {f} * IsLocalRing.maximalIdeal R :=
    hle (h ▸ Ideal.mem_span_singleton_self f)
  obtain ⟨t, htm, hft⟩ := Ideal.mem_span_singleton_mul.mp hfm
  have h1 : f * (1 - t) = 0 := by linear_combination -hft
  have ht : t = 1 := by
    have := (mul_eq_zero.mp h1).resolve_left hf
    linear_combination -this
  exact (IsLocalRing.mem_maximalIdeal _).mp htm (ht ▸ isUnit_one)

theorem factorLemma_left {I J : Ideal R} {f : R} (hf : f ≠ 0) (h : I * J = Ideal.span {f}) :
    ∃ a : R, a ≠ 0 ∧ I = Ideal.span {a} := by
  obtain ⟨a, ha, b, hb, u, hu, hab⟩ := factorLemma_exists_unit hf h
  have hab0 : a * b ≠ 0 := by
    rw [hab]
    exact mul_ne_zero hf hu.ne_zero
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
  refine ⟨a, left_ne_zero_of_mul hab0, le_antisymm ?_ ?_⟩
  · intro x hx
    have hxb : x * b ∈ Ideal.span {f} := h ▸ Ideal.mul_mem_mul hx hb
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hxb
    rw [Ideal.mem_span_singleton']
    refine ⟨↑hu.unit⁻¹ * q, mul_right_cancel₀ hb0 ?_⟩
    have hinv : (↑hu.unit⁻¹ : R) * u = 1 := hu.val_inv_mul
    linear_combination (↑hu.unit⁻¹ * q) * hab + (q * f) * hinv + hq
  · rw [Ideal.span_singleton_le_iff_mem]
    exact ha

theorem factorLemma_right {I J : Ideal R} {f : R} (hf : f ≠ 0) (h : I * J = Ideal.span {f}) :
    ∃ b : R, b ≠ 0 ∧ J = Ideal.span {b} :=
  factorLemma_left hf (by rw [mul_comm]; exact h)

end Domain

section NonZeroDivisor

variable {R : Type*} [CommRing R] [IsLocalRing R]

private lemma factorLemma_exists_unit_of_nonZeroDivisor {I J : Ideal R} {f : R} (hf : f ∈ nonZeroDivisors R)
    (h : I * J = Ideal.span {f}) :
    ∃ a ∈ I, ∃ b ∈ J, ∃ u : R, IsUnit u ∧ a * b = f * u := by
  by_contra hne
  push Not at hne
  have hle : I * J ≤ Ideal.span {f} * IsLocalRing.maximalIdeal R := by
    rw [Ideal.mul_le]
    intro a ha b hb
    have hab : a * b ∈ Ideal.span {f} := h ▸ Ideal.mul_mem_mul ha hb
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hab
    have hrm : r ∈ IsLocalRing.maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact hne a ha b hb r hu (by rw [← hr, mul_comm])
    rw [← hr, mul_comm r f]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self f) hrm
  have hfm : f ∈ Ideal.span {f} * IsLocalRing.maximalIdeal R :=
    hle (h ▸ Ideal.mem_span_singleton_self f)
  obtain ⟨t, htm, hft⟩ := Ideal.mem_span_singleton_mul.mp hfm
  have h1 : (1 - t) * f = 0 := by linear_combination -hft
  have ht : t = 1 := by
    have := (mul_right_mem_nonZeroDivisors_eq_zero_iff hf).mp h1
    linear_combination -this
  exact (IsLocalRing.mem_maximalIdeal _).mp htm (ht ▸ isUnit_one)

theorem factorLemma_left_of_nonZeroDivisor {I J : Ideal R} {f : R} (hf : f ∈ nonZeroDivisors R)
    (h : I * J = Ideal.span {f}) :
    ∃ a ∈ nonZeroDivisors R, I = Ideal.span {a} := by
  obtain ⟨a, ha, b, hb, u, hu, hab⟩ := factorLemma_exists_unit_of_nonZeroDivisor hf h
  have hab0 : a * b ∈ nonZeroDivisors R := by
    rw [hab]
    exact mul_mem_nonZeroDivisors.mpr ⟨hf, hu.mem_nonZeroDivisors⟩
  have hb0 : b ∈ nonZeroDivisors R := (mul_mem_nonZeroDivisors.mp hab0).2
  refine ⟨a, (mul_mem_nonZeroDivisors.mp hab0).1, le_antisymm ?_ ?_⟩
  · intro x hx
    have hxb : x * b ∈ Ideal.span {f} := h ▸ Ideal.mul_mem_mul hx hb
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hxb
    rw [Ideal.mem_span_singleton']
    refine ⟨↑hu.unit⁻¹ * q, ?_⟩
    have hinv : (↑hu.unit⁻¹ : R) * u = 1 := hu.val_inv_mul
    have h0 : (↑hu.unit⁻¹ * q * a - x) * b = 0 := by
      linear_combination (↑hu.unit⁻¹ * q) * hab + (q * f) * hinv + hq
    have := (mul_right_mem_nonZeroDivisors_eq_zero_iff hb0).mp h0
    linear_combination this
  · rw [Ideal.span_singleton_le_iff_mem]
    exact ha

theorem factorLemma_right_of_nonZeroDivisor {I J : Ideal R} {f : R} (hf : f ∈ nonZeroDivisors R)
    (h : I * J = Ideal.span {f}) :
    ∃ b ∈ nonZeroDivisors R, J = Ideal.span {b} :=
  factorLemma_left_of_nonZeroDivisor hf (by rw [mul_comm]; exact h)

end NonZeroDivisor

end Together.Embedded.FactorLemma
