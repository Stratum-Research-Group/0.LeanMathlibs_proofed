import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.ReesAlgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.ReesCriteria
open Polynomial

section

variable {R : Type*} [CommRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.exists_integral_equation_of_isIntegral_rees (I : Ideal R) (x : R) (h : IsIntegral (reesAlgebra I) (C x * X)) :
    ∃ (n : ℕ) (c : ℕ → R), (∀ i, c i ∈ I ^ i) ∧
      x ^ n + ∑ i ∈ Finset.range n, c (i + 1) * x ^ (n - 1 - i) = 0 := by
  obtain ⟨p, hp, hroot⟩ := h
  refine ⟨p.natDegree, fun k => ((p.coeff (p.natDegree - k) : reesAlgebra I) : R[X]).coeff k,
    fun k => (p.coeff (p.natDegree - k)).2 k, ?_⟩
  set n := p.natDegree with hn
  have h1 := congrArg (fun q : R[X] => q.coeff n) hroot
  simp only [eval₂_eq_sum_range, finsetSum_coeff, coeff_zero] at h1
  rw [← hn, Finset.sum_range_succ] at h1
  have key : ∀ j, j ≤ n → (algebraMap (reesAlgebra I) R[X] (p.coeff j) * (C x * X) ^ j).coeff n
      = ((p.coeff j : reesAlgebra I) : R[X]).coeff (n - j) * x ^ j := by
    intro j hj
    rw [mul_pow, ← C_pow, ← mul_assoc, coeff_mul_X_pow', if_pos hj, coeff_mul_C]
    rfl
  rw [key n le_rfl, Finset.sum_congr rfl (fun j hj => key j (Finset.mem_range.mp hj).le)] at h1
  have hr : ∑ i ∈ Finset.range n,
        ((p.coeff (n - (i + 1)) : reesAlgebra I) : R[X]).coeff (i + 1) * x ^ (n - 1 - i)
      = ∑ j ∈ Finset.range n, ((p.coeff j : reesAlgebra I) : R[X]).coeff (n - j) * x ^ j := by
    rw [← Finset.sum_range_reflect
      (fun j => ((p.coeff j : reesAlgebra I) : R[X]).coeff (n - j) * x ^ j) n]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have e1 : n - (i + 1) = n - 1 - i := by omega
    have e2 : n - (n - 1 - i) = i + 1 := by omega
    simp only [e1, e2]
  rw [hr]
  rw [Nat.sub_self, hn, hp.coeff_natDegree, ← hn] at h1
  simp only [OneMemClass.coe_one, AddMonoidAlgebra.coeff_one_zero, one_mul] at h1
  rw [add_comm]
  exact h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.isIntegral_rees_of_integral_equation (I : Ideal R) (x : R) (n : ℕ) (c : ℕ → R)
    (hc : ∀ i, IsIntegral (reesAlgebra I) (C (c (i + 1)) * X ^ (i + 1)))
    (he : x ^ n + ∑ i ∈ Finset.range n, c (i + 1) * x ^ (n - 1 - i) = 0) :
    IsIntegral (reesAlgebra I) (C x * X) := by
  let S := integralClosure (reesAlgebra I) R[X]
  let y : ℕ → S := fun i =>
    ⟨C (c (i + 1)) * X ^ (i + 1), (mem_integralClosure_iff _ _).mpr (hc i)⟩
  let q : S[X] := X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (y i) * X ^ (n - 1 - i)
  have hq : q.Monic := by
    apply monic_X_pow_add
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    have hlt : n - 1 - i < n := by omega
    exact WithBot.coe_lt_coe.mpr hlt
  have hS : IsIntegral S (C x * X) := by
    refine ⟨q, hq, ?_⟩
    simp only [q, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C]
    have ht : ∀ i ∈ Finset.range n, algebraMap S R[X] (y i) * (C x * X) ^ (n - 1 - i)
        = C (c (i + 1) * x ^ (n - 1 - i)) * X ^ n := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have e : (X : R[X]) ^ n = X ^ (i + 1) * X ^ (n - 1 - i) := by
        rw [← pow_add]
        congr 1
        omega
      show (C (c (i + 1)) * X ^ (i + 1)) * (C x * X) ^ (n - 1 - i) = _
      rw [e, mul_pow, C_mul, C_pow]
      ring
    rw [Finset.sum_congr rfl ht, ← Finset.sum_mul, ← map_sum, mul_pow, ← C_pow, ← add_mul,
      ← C_add, he, C_0, zero_mul]
  exact isIntegral_trans (C x * X) hS

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.isIntegral_rees_of_pow_mem (I : Ideal R) (i r0 : ℕ) (hr0 : 1 ≤ r0) {s : R} (hs : s ^ r0 ∈ I ^ (i * r0)) :
    IsIntegral (reesAlgebra I) (C s * X ^ i) := by
  refine IsIntegral.of_pow (n := r0) (by omega) ?_
  have hm : (C s * X ^ i) ^ r0 ∈ reesAlgebra I := by
    rw [mul_pow, ← C_pow, ← pow_mul, mem_reesAlgebra_iff]
    intro k
    rw [coeff_C_mul_X_pow]
    split_ifs with h
    · subst h
      exact hs
    · exact Submodule.zero_mem _
  exact isIntegral_algebraMap (R := reesAlgebra I) (A := R[X]) (x := ⟨_, hm⟩)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.ReesCriteria
