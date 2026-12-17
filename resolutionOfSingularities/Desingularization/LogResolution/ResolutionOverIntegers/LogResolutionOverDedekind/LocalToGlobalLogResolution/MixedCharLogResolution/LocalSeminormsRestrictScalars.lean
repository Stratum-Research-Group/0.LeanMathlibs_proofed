import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.RestrictSubalgebra
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace PointValuation

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem v_zero (w : LocalSeminorm k K) : w.v 0 = 0 :=
  (w.supp 0 (Subalgebra.zero_mem _)).mpr (fun h => h.2.1 rfl)

theorem v_pow (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simpa using w.one
  | succ n ih => rw [pow_succ, w.mul _ (Subalgebra.pow_mem _ hx n) _ hx, ih, pow_succ]

theorem v_neg (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  have hm1 : (-1 : K) ∈ w.R := Subalgebra.neg_mem _ (Subalgebra.one_mem _)
  have h1 : w.v (-1) = 1 := by
    have hm := w.mul (-1) hm1 (-1) hm1
    rw [neg_one_mul, neg_neg, w.one] at hm
    have h2 : (w.v (-1) - 1) * (w.v (-1) + 1) = 0 := by linear_combination -hm
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · linarith [w.nonneg (-1)]
  rw [neg_eq_neg_one_mul, w.mul _ hm1 _ hx, h1, one_mul]

theorem sum_mem_and_v_sum_lt (w : LocalSeminorm k K) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → K) {B : ℝ} (hB : 0 < B) :
    (∀ i ∈ s, f i ∈ w.R ∧ w.v (f i) < B) → (∑ i ∈ s, f i) ∈ w.R ∧ w.v (∑ i ∈ s, f i) < B := by
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty, v_zero]
    exact ⟨Subalgebra.zero_mem _, hB⟩
  · intro a s ha ih hf
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨Subalgebra.add_mem _ h1.1 h2.1, lt_of_le_of_lt (w.add _ h1.1 _ h2.1) (max_lt h1.2 h2.2)⟩

theorem v_le_one_of_isIntegral (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) (hi : IsIntegral k x) : w.v x ≤ 1 := by
  obtain ⟨p, hp, hpx⟩ := hi
  by_contra hlt0
  have hlt : 1 < w.v x := not_le.mp hlt0
  have hsum : Polynomial.aeval x p = ∑ i ∈ Finset.range p.natDegree, p.coeff i • x ^ i + x ^ p.natDegree := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul]
  have h0 : Polynomial.aeval x p = 0 := by rwa [Polynomial.aeval_def]
  rw [h0] at hsum
  have hxn : x ^ p.natDegree = -(∑ i ∈ Finset.range p.natDegree, p.coeff i • x ^ i) := by
    linear_combination -hsum
  have hB : 0 < w.v x ^ p.natDegree := pow_pos (by linarith) _
  have hS := sum_mem_and_v_sum_lt w (Finset.range p.natDegree) (fun i => p.coeff i • x ^ i) hB (by
    intro i hi
    have hxi : x ^ i ∈ w.R := Subalgebra.pow_mem _ hx i
    have hc : algebraMap k K (p.coeff i) ∈ w.R := Subalgebra.algebraMap_mem _ _
    refine ⟨Subalgebra.smul_mem _ hxi _, ?_⟩
    show w.v (p.coeff i • x ^ i) < _
    rw [Algebra.smul_def, w.mul _ hc _ hxi, v_pow w hx]
    calc w.v (algebraMap k K (p.coeff i)) * w.v x ^ i ≤ 1 * w.v x ^ i :=
          mul_le_mul_of_nonneg_right (w.triv _) (pow_nonneg (w.nonneg x) i)
      _ = w.v x ^ i := one_mul _
      _ < w.v x ^ p.natDegree := pow_lt_pow_right₀ hlt (Finset.mem_range.mp hi))
  have hE : w.v (x ^ p.natDegree) = w.v x ^ p.natDegree := v_pow w hx _
  rw [hxn, v_neg w hS.1] at hE
  exact lt_irrefl _ (hE ▸ hS.2)

end

end PointValuation

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange
