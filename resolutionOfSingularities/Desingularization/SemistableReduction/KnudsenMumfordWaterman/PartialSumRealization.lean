import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IndexDecrease
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ChartCombinations
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IntPartialSums

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem partialSumSqDiff_eq_sumSqDiff_of_partialSum_eq {n : ℕ} {r : Fin n → ℕ} (D : SubdivisionStepData n r) (i : Fin n) (p : RatVec (r i)) (F : ℕ → ℤ)
    (h : ∀ t, D.partialSum i p t = F t) : D.partialSumSqDiff i p = (sumSqDiff D.N F : ℚ) := by
  unfold SubdivisionStepData.partialSumSqDiff sumSqDiff
  push_cast
  simp only [h]

theorem values_zero_one_or_zero_neg_one_of_eq_apply_ge (N : ℕ) (u : ℕ → ℤ) (h0 : u 0 = 0) (htop : ∀ t, N ≤ t → u t = u N)
    (hb : ∀ t ≤ N, ∀ t' ≤ N, |u t' - u t| ≤ 1) :
    (∀ t, u t = 0 ∨ u t = 1) ∨ (∀ t, u t = 0 ∨ u t = -1) := by
  have hred : ∀ t, u t = u (min t N) := fun t => by
    rcases le_total t N with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, htop t h]
  have hone : ∀ t, -1 ≤ u t ∧ u t ≤ 1 := fun t => by
    have := abs_le.1 (hb 0 (Nat.zero_le _) (min t N) (min_le_right _ _))
    rw [h0, sub_zero, ← hred] at this
    exact this
  by_cases hneg : ∃ t, u t = -1
  · obtain ⟨t0, ht0⟩ := hneg
    right
    intro t
    have h1 := abs_le.1 (hb (min t0 N) (min_le_right _ _) (min t N) (min_le_right _ _))
    rw [← hred t, ← hred t0, ht0] at h1
    have := hone t
    omega
  · left
    intro t
    have := hone t
    have : u t ≠ -1 := fun h => hneg ⟨t, h⟩
    omega

theorem cast_sub_eq_of_sub_eq (a b c : ℤ) (h : a - b = c) : (a : ℚ) - b = c := by
  rw [← h]; push_cast; ring

section
variable {n : ℕ} {r : Fin n → ℕ} {D : SubdivisionStepData n r} {i : Fin n} {ρ R : Finset (RatVec (r i))}

theorem numbering_injOn_and_mem_Icc (hD : D.IsAdmissible) (hch : D.IsChart i ρ R) :
    Set.InjOn (D.ν i) R ∧ (∀ a ∈ R, 1 ≤ D.ν i a) ∧ ∀ a ∈ R, D.ν i a ≤ D.N :=
  ⟨(hD.injOnA i).mono (Finset.coe_subset.2 (isChart_subset_points hch)), fun a ha => (hD.nuBetweenOneAndN i a (isChart_subset_points hch ha)).1,
    fun a ha => (hD.nuBetweenOneAndN i a (isChart_subset_points hch ha)).2⟩

theorem exists_mem_chartRefinedPoints_partialSum_eq (hChartCoeffsOfCombination : ChartCoeffsOfCombination) (hD : D.IsAdmissible) (hch : D.IsChart i ρ R) {k : ℕ}
    (hk : D.X.l i (D.markedPoint i ρ) = k * D.s.c) (ξ : ℕ) (hfr : ¬ Marks D.M i ρ → ξ = 0) (f : ℕ → ℤ)
    (hf0 : f 0 = 0) (hfc : ∀ m, (∀ a ∈ R, D.ν i a ≠ m + 1) → f (m + 1) = f m) (hfm : Monotone f)
    (hfe : (k : ℤ) * ξ + f D.N = D.e) :
    ∃ q, q ∈ D.chartRefinedPoints i ρ R ∧ D.markedCoeff i q = ξ ∧ (∀ t, D.partialSum i q t = f t) ∧
      q = (ξ : ℚ) • D.markedPoint i ρ + ∑ a ∈ R, ((f (D.ν i a) - f (D.ν i a - 1) : ℤ) : ℚ) • a := by
  obtain ⟨hinj, h1, hN⟩ := numbering_injOn_and_mem_Icc hD hch
  have hg : ∀ a ∈ R, (((f (D.ν i a) - f (D.ν i a - 1)).toNat : ℕ) : ℤ) = f (D.ν i a) - f (D.ν i a - 1) :=
    fun a _ => Int.toNat_of_nonneg (sub_nonneg.2 (hfm (Nat.sub_le _ _)))
  have hsum : k * ξ + ∑ a ∈ R, (f (D.ν i a) - f (D.ν i a - 1)).toNat = D.e := by
    have : ((k * ξ + ∑ a ∈ R, (f (D.ν i a) - f (D.ν i a - 1)).toNat : ℕ) : ℤ) = D.e := by
      push_cast
      rw [Finset.sum_congr rfl hg,
        ← partialSumInt_eq_sum_of_le R (D.ν i) (fun a => f (D.ν i a) - f (D.ν i a - 1)) hN le_rfl,
        partialSumInt_differences_eq R (D.ν i) hinj h1 f hf0 hfc]
      exact hfe
    exact_mod_cast this
  obtain ⟨hB, hxr, hyr, hyr0⟩ := mem_chartRefinedPoints_of_coeffs hChartCoeffsOfCombination hD hch hk ξ (fun a => (f (D.ν i a) - f (D.ν i a - 1)).toNat)
    hfr hsum
  refine ⟨_, hB, hxr, fun t => ?_, ?_⟩
  · rw [partialSum_eq_sum_filter hch hyr hyr0 t, ← partialSumInt_differences_eq R (D.ν i) hinj h1 f hf0 hfc t]
    unfold partialSumInt
    push_cast
    refine Finset.sum_congr rfl fun a ha => ?_
    exact_mod_cast hg a (Finset.mem_filter.1 ha).1
  · congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have h' : (((f (D.ν i a) - f (D.ν i a - 1)).toNat : ℕ) : ℚ) = ((f (D.ν i a) - f (D.ν i a - 1) : ℤ) : ℚ) := by
      exact_mod_cast hg a ha
    rw [h']

end

end Desingularization.SemistableReduction.RationalConeComplexes
