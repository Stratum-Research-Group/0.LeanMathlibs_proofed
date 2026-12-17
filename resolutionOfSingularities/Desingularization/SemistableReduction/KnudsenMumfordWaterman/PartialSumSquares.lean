import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IndexDecrease
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ChartCombinations
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.NatPartialSums

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem sum_range_succ_cast_le_sq (N : ℕ) : ∑ t' ∈ Finset.range (N + 1), (t' : ℚ) ≤ (N : ℚ) ^ 2 := by
  have h := Finset.sum_range_id_mul_two (N + 1)
  have h2 : ∑ t' ∈ Finset.range (N + 1), t' ≤ N ^ 2 := by
    simp only [Nat.add_sub_cancel] at h
    nlinarith
  have h3 := (Nat.cast_le (α := ℚ)).mpr h2
  push_cast at h3
  exact h3

theorem sum_sq_sub_nonneg_and_lt_of_bounded (N e : ℕ) (sv : ℕ → ℚ) (h0 : ∀ t, 0 ≤ sv t) (he : ∀ t, sv t ≤ e) :
    0 ≤ ∑ t' ∈ Finset.range (N + 1), ∑ t ∈ Finset.range t', (sv t' - sv t) ^ 2 ∧
    ∑ t' ∈ Finset.range (N + 1), ∑ t ∈ Finset.range t', (sv t' - sv t) ^ 2 <
      (N : ℚ) ^ 2 * (e : ℚ) ^ 2 + 1 := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have h1 : ∑ t' ∈ Finset.range (N + 1), ∑ t ∈ Finset.range t', (sv t' - sv t) ^ 2 ≤
        ∑ t' ∈ Finset.range (N + 1), (t' : ℚ) * (e : ℚ) ^ 2 := by
      apply Finset.sum_le_sum
      intro t' _
      calc ∑ t ∈ Finset.range t', (sv t' - sv t) ^ 2 ≤ ∑ t ∈ Finset.range t', (e : ℚ) ^ 2 :=
            Finset.sum_le_sum fun t _ => by
              have := h0 t; have := h0 t'; have := he t; have := he t'; nlinarith
        _ = (t' : ℚ) * (e : ℚ) ^ 2 := by simp
    have h2 : ∑ t' ∈ Finset.range (N + 1), (t' : ℚ) * (e : ℚ) ^ 2 ≤ (N : ℚ) ^ 2 * (e : ℚ) ^ 2 := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_range_succ_cast_le_sq N) (sq_nonneg _)
    linarith

theorem smul_add_sum_smul_add_eq {r : ℕ} (μ : RatVec r) (R : Finset (RatVec r)) (A A' : ℚ) (f f' : RatVec r → ℚ) :
    (A • μ + ∑ a ∈ R, f a • a) + (A' • μ + ∑ a ∈ R, f' a • a) =
      (A + A') • μ + ∑ a ∈ R, (f a + f' a) • a := by
  simp only [add_smul, Finset.sum_add_distrib]; abel

section
variable {n : ℕ} {r : Fin n → ℕ} {D : SubdivisionStepData n r} {i : Fin n} {ρ R : Finset (RatVec (r i))}

theorem partialSumSqDiff_bounds_of_mem_chartRefinedPoints (hChartCoeffsOfCombination : ChartCoeffsOfCombination) (hD : D.IsAdmissible) (hch : D.IsChart i ρ R) {k : ℕ}
    (hk : D.X.l i (D.markedPoint i ρ) = k * D.s.c) {p : RatVec (r i)} (hp : p ∈ D.chartRefinedPoints i ρ R) :
    0 ≤ D.partialSumSqDiff i p ∧ D.partialSumSqDiff i p < (D.N : ℚ) ^ 2 * (D.e : ℚ) ^ 2 + 1 := by
  obtain ⟨ξ, η, -, he, -, -, hy, hy0⟩ := exists_coeffs_of_mem_chartRefinedPoints hChartCoeffsOfCombination hD hch hk hp
  have hsv : ∀ t, D.partialSum i p t = (partialSumNat R (D.ν i) η t : ℚ) := by
    intro t
    rw [partialSum_eq_sum_filter hch (η := fun a => (η a : ℚ)) hy hy0 t]
    unfold partialSumNat; push_cast; rfl
  have hle : ∀ t, D.partialSum i p t ≤ D.e := by
    intro t
    rw [hsv t]
    have h1 := partialSumNat_le_sum (R := R) (ν := D.ν i) η t
    have h2 : ∑ a ∈ R, η a ≤ D.e := by omega
    exact_mod_cast h1.trans h2
  have h0 : ∀ t, 0 ≤ D.partialSum i p t := fun t => by rw [hsv t]; exact Nat.cast_nonneg _
  exact sum_sq_sub_nonneg_and_lt_of_bounded D.N D.e (D.partialSum i p) h0 hle

theorem markedCoeff_le_add_one_of_isTight (h20 : NotTightOfSmallerCombination) (hChartCoeffsOfCombination : ChartCoeffsOfCombination) (hD : D.IsAdmissible) (hch : D.IsChart i ρ R) {S : Finset (RatVec (r i))}
    (hS : IsTight (D.chartRefinedPoints i ρ R) (D.concaveWeight i) S) {p p' : RatVec (r i)} (hp : p ∈ S) (hp' : p' ∈ S) :
    D.markedCoeff i p' ≤ D.markedCoeff i p + 1 := by
  obtain ⟨k, hk⟩ := exists_heightForm_markedPoint_eq_nat_mul_level (ρ := ρ) hD
  have bp := partialSumSqDiff_bounds_of_mem_chartRefinedPoints hChartCoeffsOfCombination hD hch hk (hS.1 hp)
  have bp' := partialSumSqDiff_bounds_of_mem_chartRefinedPoints hChartCoeffsOfCombination hD hch hk (hS.1 hp')
  obtain ⟨ξ, η, hfr, he, hpv, hx, -, -⟩ := exists_coeffs_of_mem_chartRefinedPoints hChartCoeffsOfCombination hD hch hk (hS.1 hp)
  obtain ⟨ξ', η', hfr', he', hpv', hx', -, -⟩ := exists_coeffs_of_mem_chartRefinedPoints hChartCoeffsOfCombination hD hch hk (hS.1 hp')
  rw [hx, hx']
  by_contra hlt
  have h2 : ξ + 2 ≤ ξ' := by
    have : (ξ : ℚ) + 1 < ξ' := lt_of_not_ge hlt
    have : ξ + 1 < ξ' := by exact_mod_cast this
    omega
  have hm : Marks D.M i ρ := by
    by_contra h
    have := hfr' h
    omega
  have hkk : k ≤ ∑ a ∈ R, η a := by
    have := Nat.mul_le_mul_left k h2
    rw [mul_add] at this
    omega
  obtain ⟨γ, hγ, hγs⟩ := exists_pointwise_le_sum_eq_of_le_sum R η k hkk
  have hk1 : k ≤ k * ξ' := Nat.le_mul_of_pos_right k (by omega)
  obtain ⟨hq, hxq, -, -⟩ := mem_chartRefinedPoints_of_coeffs hChartCoeffsOfCombination hD hch hk (ξ + 1) (fun a => η a - γ a) (fun h => absurd hm h)
    (by rw [Finset.sum_tsub_distrib _ (fun a _ => hγ a), hγs, mul_add, mul_one]; omega)
  obtain ⟨hq', hxq', -, -⟩ := mem_chartRefinedPoints_of_coeffs hChartCoeffsOfCombination hD hch hk (ξ' - 1) (fun a => η' a + γ a) (fun h => absurd hm h)
    (by rw [Nat.mul_sub_one, Finset.sum_add_distrib, hγs]; omega)
  have bq := partialSumSqDiff_bounds_of_mem_chartRefinedPoints hChartCoeffsOfCombination hD hch hk hq
  have bq' := partialSumSqDiff_bounds_of_mem_chartRefinedPoints hChartCoeffsOfCombination hD hch hk hq'
  refine not_isTight_of_add_eq_add_of_lt h20 hS.1 hp hp' hq hq' ?_ ?_ hS
  · have hc1 : ((ξ + 1 : ℕ) : ℚ) + ((ξ' - 1 : ℕ) : ℚ) = (ξ : ℚ) + ξ' := by
      rw [Nat.cast_sub (by omega : 1 ≤ ξ')]; push_cast; ring
    have hc2 : ∀ a, ((η a - γ a : ℕ) : ℚ) + ((η' a + γ a : ℕ) : ℚ) = (η a : ℚ) + η' a := by
      intro a; rw [Nat.cast_sub (hγ a)]; push_cast; ring
    rw [hpv, hpv', smul_add_sum_smul_add_eq, smul_add_sum_smul_add_eq, hc1]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [hc2 a]
  · have hK : (0 : ℚ) ≤ (D.N : ℚ) ^ 2 * (D.e : ℚ) ^ 2 := by positivity
    have h2q : (ξ : ℚ) + 2 ≤ ξ' := by exact_mod_cast h2
    have hprod := mul_le_mul_of_nonneg_left h2q (by linarith : (0 : ℚ) ≤ (D.N : ℚ) ^ 2 * (D.e : ℚ) ^ 2 + 1)
    have hxq2 : D.markedCoeff i (((ξ + 1 : ℕ) : ℚ) • D.markedPoint i ρ + ∑ a ∈ R, ((η a - γ a : ℕ) : ℚ) • a) = (ξ : ℚ) + 1 := by
      rw [hxq]; push_cast; ring
    have hxq2' : D.markedCoeff i (((ξ' - 1 : ℕ) : ℚ) • D.markedPoint i ρ + ∑ a ∈ R, ((η' a + γ a : ℕ) : ℚ) • a) = (ξ' : ℚ) - 1 := by
      rw [hxq', Nat.cast_sub (by omega : 1 ≤ ξ')]; push_cast; ring
    simp only [SubdivisionStepData.concaveWeight]
    rw [hx, hx', hxq2, hxq2']
    nlinarith [bp.1, bp'.1, bq.2, bq'.2]

theorem abs_markedCoeff_sub_le_one_of_isTight (h20 : NotTightOfSmallerCombination) (hChartCoeffsOfCombination : ChartCoeffsOfCombination) (hD : D.IsAdmissible) (hch : D.IsChart i ρ R) {S : Finset (RatVec (r i))}
    (hS : IsTight (D.chartRefinedPoints i ρ R) (D.concaveWeight i) S) {p p' : RatVec (r i)} (hp : p ∈ S) (hp' : p' ∈ S) :
    |D.markedCoeff i p - D.markedCoeff i p'| ≤ 1 := by
  have h1 := markedCoeff_le_add_one_of_isTight h20 hChartCoeffsOfCombination hD hch hS hp hp'
  have h2 := markedCoeff_le_add_one_of_isTight h20 hChartCoeffsOfCombination hD hch hS hp' hp
  rw [abs_le]; constructor <;> linarith

end

end Desingularization.SemistableReduction.RationalConeComplexes
