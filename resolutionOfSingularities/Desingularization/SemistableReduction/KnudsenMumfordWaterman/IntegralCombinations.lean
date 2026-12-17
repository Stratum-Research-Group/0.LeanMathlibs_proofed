import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IntegralCoefficients
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ChartCombinations

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes

namespace IntegralCombinations

theorem exists_int_combination_of_mem_intSpan_insert {r : ℕ} (μ : RatVec r) (R : Finset (RatVec r)) {p : RatVec r} (hp : p ∈ intSpan (insert μ R)) :
    ∃ (k : ℤ) (m : RatVec r → ℤ), p = (k : ℚ) • μ + ∑ a ∈ R, (m a : ℚ) • a := by
  induction hp using AddSubgroup.closure_induction with
  | mem x hx =>
    rw [Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · exact ⟨1, 0, by simp⟩
    · have hx' : x ∈ R := by simpa using hx
      exact ⟨0, fun a => if a = x then 1 else 0, by simp [hx']⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨k1, m1, rfl⟩ := hx
    obtain ⟨k2, m2, rfl⟩ := hy
    exact ⟨k1 + k2, m1 + m2, by simp [add_smul, Finset.sum_add_distrib]; abel⟩
  | neg x _ hx =>
    obtain ⟨k1, m1, rfl⟩ := hx
    exact ⟨-k1, -m1, by simp [neg_smul, Finset.sum_neg_distrib]; abel⟩

theorem sum_smul_mem_intSpan_of_mem_intSubring {r : ℕ} (S : Finset (RatVec r)) (c : RatVec r → ℚ) (hc : ∀ q ∈ S, c q ∈ intSubring) :
    ∑ q ∈ S, c q • q ∈ intSpan S := by
  refine AddSubgroup.sum_mem _ fun q hq => ?_
  obtain ⟨k, hk⟩ := isIntegerRat_iff_mem_intSubring.2 (hc q hq)
  rw [hk, Int.cast_smul_eq_zsmul ℚ k q]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simpa using hq)) k

theorem sum_smul_eq_smul_add_sum_smul {r : ℕ} (S R : Finset (RatVec r)) (μ : RatVec r) (c X : RatVec r → ℚ) (Y : RatVec r → RatVec r → ℚ)
    (hrep : ∀ q ∈ S, q = X q • μ + ∑ a ∈ R, Y q a • a) :
    ∑ q ∈ S, c q • q = (∑ q ∈ S, c q * X q) • μ + ∑ a ∈ R, (∑ q ∈ S, c q * Y q a) • a := by
  rw [Finset.sum_congr rfl (g := fun q => c q • (X q • μ + ∑ a ∈ R, Y q a • a))
    (fun q hq => by rw [← hrep q hq])]
  simp only [smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib, Finset.sum_smul]
  congr 1
  exact Finset.sum_comm

end IntegralCombinations

end Desingularization.SemistableReduction.RationalConeComplexes
