import Mathlib

namespace Foliation.Curves.GaloisCharts

open Finset

theorem isIntegral_sum_filter_lt_mul_zpow_of_sum_eq_zero {R L : Type*} [CommRing R] [Field L] [Algebra R L]
    (a : ℕ → R) (n k m : ℕ) (hm : m ≤ 1) (x : L) (hx : x ≠ 0)
    (h : ∑ i ∈ range (n + 1), algebraMap R L (a i) * x ^ i = 0) :
    IsIntegral R (∑ i ∈ (range (n + 1)).filter (· < k),
      algebraMap R L (a i) * x ^ ((i : ℤ) - k + m)) := by
  have hid : ∀ e : ℤ, ∑ i ∈ range (n + 1), algebraMap R L (a i) * x ^ ((i : ℤ) + e) = 0 := by
    intro e
    have hp : ∀ i : ℕ, algebraMap R L (a i) * x ^ ((i : ℤ) + e)
        = algebraMap R L (a i) * x ^ i * x ^ e := fun i => by
      rw [zpow_add₀ hx, zpow_natCast, mul_assoc]
    simp_rw [hp, ← Finset.sum_mul, h, zero_mul]
  let N : Submodule R L := Submodule.span R ((fun e : ℤ => x ^ e) '' Set.Icc (-(k : ℤ)) n)
  have hmem : ∀ e : ℤ, -(k : ℤ) ≤ e → e ≤ n → x ^ e ∈ N := fun e h1 h2 =>
    Submodule.subset_span ⟨e, ⟨h1, h2⟩, rfl⟩
  refine isIntegral_of_smul_mem_submodule N ?_ ?_ _ ?_
  · intro hbot
    have h0 : x ^ (0 : ℤ) ∈ N := hmem 0 (by omega) (by omega)
    rw [hbot, Submodule.mem_bot, zpow_zero] at h0
    exact one_ne_zero h0
  · exact Submodule.fg_span ((Set.finite_Icc _ _).image _)
  · intro u hu
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨e, ⟨he1, he2⟩, rfl⟩ := hy
      rw [smul_eq_mul, Finset.sum_mul]
      by_cases hme : -(m : ℤ) ≤ e
      · refine Submodule.sum_mem _ fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        rw [mul_assoc, ← zpow_add₀ hx, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (hmem _ (by omega) (by omega))
      · have hsplit := Finset.sum_filter_add_sum_filter_not (range (n + 1)) (· < k)
            (fun i => algebraMap R L (a i) * x ^ ((i : ℤ) + (-(k : ℤ) + m + e)))
        rw [hid] at hsplit
        have hre : ∑ i ∈ (range (n + 1)).filter (· < k),
              algebraMap R L (a i) * x ^ ((i : ℤ) - k + m) * x ^ e
            = ∑ i ∈ (range (n + 1)).filter (· < k),
              algebraMap R L (a i) * x ^ ((i : ℤ) + (-(k : ℤ) + m + e)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_assoc, ← zpow_add₀ hx]
          congr 2
          ring
        rw [hre, eq_neg_of_add_eq_zero_left hsplit]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => ?_)
        simp only [Finset.mem_filter, Finset.mem_range, not_lt] at hi
        rw [← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (hmem _ (by omega) (by omega))
    | zero => simp
    | add y w _ _ hy hw => rw [smul_add]; exact Submodule.add_mem _ hy hw
    | smul r y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ _ hy

end Foliation.Curves.GaloisCharts
