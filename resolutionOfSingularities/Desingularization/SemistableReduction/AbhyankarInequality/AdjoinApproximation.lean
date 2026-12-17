import Desingularization.SemistableReduction.AbhyankarInequality.SumsOfDistinctValues
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.SumOfDistinctValues
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

lemma exists_mem_adjoin_valuation_div_sub_lt {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {a s : Ω}
    (ha : a ∈ Algebra.adjoin k T) (hs : s ∈ Algebra.adjoin k T) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ r ∈ Algebra.adjoin k T, w (a / s - r) < ε := by
  by_cases hs0 : s = 0
  · exact ⟨0, Subalgebra.zero_mem _, by rw [hs0, div_zero, sub_zero, map_zero]; exact hε⟩
  by_cases ha0 : a = 0
  · exact ⟨0, Subalgebra.zero_mem _, by rw [ha0, zero_div, sub_zero, map_zero]; exact hε⟩
  obtain ⟨t, htT, hlt⟩ := exists_mem_valuation_sub_lt_of_isSumOfDistinctValues hT (isSumOfDistinctValues_of_mem_adjoin hT hs) hs0
  have ht0 := ne_zero_of_mem hT htT
  have hwt : w t = w s := valuation_eq_of_valuation_sub_lt hlt
  set q := 1 - s * t⁻¹ with hq
  have hqmem : q ∈ Algebra.adjoin k T :=
    Subalgebra.sub_mem _ (Subalgebra.one_mem _)
      (Subalgebra.mul_mem _ hs (Algebra.subset_adjoin (hT.2.2.2.1 t htT)))
  have hwq : w q < 1 := by
    have hq' : q = (t - s) * t⁻¹ := by rw [hq]; field_simp
    have hws : 0 < w s := valuation_pos hs0
    rw [hq', map_mul, map_inv₀, Valuation.map_sub_swap, hwt, mul_inv_lt_iff₀ hws, one_mul]
    exact hlt
  have hwa : 0 < w a := valuation_pos ha0
  have hws : 0 < w s := valuation_pos hs0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (mul_pos hε hws) hwa) hwq
  set G := ∑ i ∈ Finset.range N, q ^ i with hG
  have hGmem : G ∈ Algebra.adjoin k T :=
    Subalgebra.sum_mem _ (fun i _ => Subalgebra.pow_mem _ hqmem i)
  have hgeom : G * (s * t⁻¹) = 1 - q ^ N := by
    have h := geom_sum_mul q N
    have hq1 : q - 1 = -(s * t⁻¹) := by rw [hq]; ring
    rw [← hG, hq1] at h
    linear_combination -h
  refine ⟨a * t⁻¹ * G, Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ha
    (Algebra.subset_adjoin (hT.2.2.2.1 t htT))) hGmem, ?_⟩
  have hid : a / s - a * t⁻¹ * G = a * q ^ N / s := by
    have h2 : a * t⁻¹ * G = a * (G * (s * t⁻¹)) / s := by field_simp
    rw [h2, hgeom]; field_simp; ring
  rw [hid, map_div₀, map_mul, map_pow, div_lt_iff₀ hws]
  rw [lt_div_iff₀ hwa] at hN
  calc w a * w q ^ N = w q ^ N * w a := mul_comm _ _
    _ < ε * w s := hN

lemma exists_mem_adjoin_valuation_sub_lt {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin k T) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ r ∈ Algebra.adjoin k T, w (x - r) < ε := by
  obtain ⟨a, ha, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  exact exists_mem_adjoin_valuation_div_sub_lt hT ha hs ε hε

end Desingularization.SemistableReduction.ImmediateExtensions.SumOfDistinctValues
