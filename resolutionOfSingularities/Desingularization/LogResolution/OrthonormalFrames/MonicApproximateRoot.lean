import Desingularization.LogResolution.OrthonormalFrames.UltrametricPolynomialEstimates
open scoped NNReal

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedSeriesSubalgebra
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

open Polynomial in
theorem exists_monic_norm_coeff_le_one_norm_eval_lt_one (Kj : Subfield Q) (G : Q[X]) (hG : ∀ i, G.coeff i ∈ Kj ∧ ‖G.coeff i‖ ≤ 1)
    (hone : ∃ i, ‖G.coeff i‖ = 1) (y : Q) (hy : ‖y‖ ≤ 1) (hGy : ‖G.eval y‖ < 1) :
    ∃ F : Polynomial Kj, F.Monic ∧ (∀ i, ‖F.coeff i‖ ≤ 1) ∧ ‖(F.map Kj.subtype).eval y‖ < 1 := by
  classical
  set S := (Finset.range (G.natDegree + 1)).filter (fun i => ‖G.coeff i‖ = 1)
  obtain ⟨i0, hi0⟩ := hone
  have hi0S : i0 ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ?_), hi0⟩
    refine le_natDegree_of_ne_zero ?_
    intro h; rw [h, norm_zero] at hi0; exact zero_ne_one hi0
  have hne : S.Nonempty := ⟨i0, hi0S⟩
  set d := S.max' hne
  have hdS : d ∈ S := S.max'_mem hne
  have hd1 : ‖G.coeff d‖ = 1 := (Finset.mem_filter.1 hdS).2
  have hdn : d < G.natDegree + 1 := Finset.mem_range.1 (Finset.mem_filter.1 hdS).1
  have hmax : ∀ i, d < i → ‖G.coeff i‖ < 1 := by
    intro i hi
    by_cases hin : i < G.natDegree + 1
    · rcases lt_or_eq_of_le (hG i).2 with h | h
      · exact h
      · exact absurd (S.le_max' i (Finset.mem_filter.2 ⟨Finset.mem_range.2 hin, h⟩)) (not_le.2 hi)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; exact zero_lt_one
  set u := G.coeff d
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hd1; exact zero_ne_one hd1
  let c : Fin d → Kj := fun i => ⟨G.coeff i / u, Kj.div_mem (hG i).1 (hG d).1⟩
  have hc : ∀ i, ‖c i‖ ≤ 1 := fun i => by
    show ‖G.coeff i / u‖ ≤ 1
    rw [norm_div, hd1, div_one]; exact (hG i).2
  refine ⟨X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_, ?_⟩
  · intro n
    rw [coeff_add, coeff_X_pow, finsetSum_coeff]
    refine norm_add_le_of_norm_le ?_ (norm_sum_le_of_norm_le _ _ zero_le_one fun i _ => ?_)
    · split_ifs <;> simp
    · rw [coeff_C_mul_X_pow]; split_ifs
      · exact hc i
      · simp
  · set Fk : Polynomial Kj := X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)
    have hev0 : (Fk.map Kj.subtype).eval y = y ^ d + ∑ i : Fin d, (G.coeff i / u) * y ^ (i : ℕ) := by
      simp only [Fk, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
        Polynomial.map_mul, Polynomial.map_C, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
      rfl
    have hev : u * (Fk.map Kj.subtype).eval y = ∑ i ∈ Finset.range (d + 1), G.coeff i * y ^ i := by
      rw [hev0, Finset.sum_range_succ, Fin.sum_univ_eq_sum_range (fun i => (G.coeff i / u) * y ^ i) d,
        mul_add, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    have hsplit := Finset.sum_range_add_sum_Ico (fun i => G.coeff i * y ^ i) (Nat.succ_le_of_lt hdn)
    rw [← eval_eq_sum_range] at hsplit
    have htail : ‖∑ i ∈ Finset.Ico (d + 1) (G.natDegree + 1), G.coeff i * y ^ i‖ < 1 :=
      norm_sum_lt_of_norm_lt _ _ zero_lt_one fun i hi => by
        rw [norm_mul, norm_pow]
        calc ‖G.coeff i‖ * ‖y‖ ^ i ≤ ‖G.coeff i‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hy
          _ < 1 := by rw [mul_one]; exact hmax i (by have := (Finset.mem_Ico.1 hi).1; omega)
    have hhead : ‖∑ i ∈ Finset.range (d + 1), G.coeff i * y ^ i‖ < 1 := by
      have : ∑ i ∈ Finset.range (d + 1), G.coeff i * y ^ i =
          G.eval y - ∑ i ∈ Finset.Ico (d + 1) (G.natDegree + 1), G.coeff i * y ^ i := by
        rw [← hsplit]; ring
      rw [this, sub_eq_add_neg]
      exact norm_add_lt_of_norm_lt hGy (by rw [norm_neg]; exact htail)
    rw [← hev, norm_mul, hd1, one_mul] at hhead
    exact hhead

theorem exists_norm_pow_sub_lt_one_of_orthogonal_basis {p : ℕ} [Fact p.Prime] [CharP Q p] (K' Kj : Subfield Q) {d e : ℕ} (b : Fin d → Q)
    (hb : ∀ i, b i ∈ Kj ∧ ‖b i‖ ≤ 1 ∧ ∃ c ∈ K', ‖b i ^ p ^ e - c‖ < 1)
    (hspan : ∀ x ∈ Kj, ∃ c : Fin d → Q, (∀ i, c i ∈ K') ∧ x = ∑ i, c i * b i)
    (horth : ∀ c : Fin d → Q, (∀ i, c i ∈ K') → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * b i'‖)
    (x : Q) (hx : x ∈ Kj) (hx1 : ‖x‖ ≤ 1) : ∃ c ∈ K', ‖x ^ p ^ e - c‖ < 1 := by
  choose c' hc'K hc' using fun i => (hb i).2.2
  obtain ⟨c, hcK, rfl⟩ := hspan x hx
  refine ⟨∑ i, c i ^ p ^ e * c' i, K'.sum_mem fun i _ => K'.mul_mem (K'.pow_mem (hcK i) _) (hc'K i), ?_⟩
  rw [sum_pow_char_pow, ← Finset.sum_sub_distrib]
  refine norm_sum_lt_of_norm_lt _ _ zero_lt_one fun i _ => ?_
  rw [mul_pow, ← mul_sub, norm_mul, norm_pow]
  calc ‖c i‖ ^ p ^ e * ‖b i ^ p ^ e - c' i‖ ≤ 1 * ‖b i ^ p ^ e - c' i‖ := by
        gcongr; exact pow_le_one₀ (norm_nonneg _) ((horth c hcK i).trans hx1)
    _ < 1 := by rw [one_mul]; exact hc' i

end
end Desingularization.LogResolution.DeckTransformations.BoundedSeriesSubalgebra
