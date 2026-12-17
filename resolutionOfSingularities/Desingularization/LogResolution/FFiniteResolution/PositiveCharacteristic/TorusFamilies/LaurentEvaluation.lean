import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NormalizationMembership
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.WeightGenerators
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations LaurentPolynomial
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_laurentEval_eq_and_coeff_zero_mem (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) {M : ℕ} (hM : 0 < M) {c : K} (hc : c ≠ 0)
    (C : Subalgebra k K) {x : K'}
    (hx : x ∈ Algebra.adjoin k (i '' (C : Set K) ∪ {μ ^ M * i c, (μ ^ M * i c)⁻¹})) :
    ∃ φ : K[T;T⁻¹], laurentEval i μ hμ φ = x ∧ φ.coeff 0 ∈ C := by
  have hu : μ ^ M * i c ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ) ((map_ne_zero i).2 hc)
  obtain ⟨N, q, hq⟩ := exists_pow_mul_eq_eval₂_of_mem_adjoin i C _ hu hx
  refine ⟨∑ n ∈ Finset.range (q.natDegree + 1),
    AddMonoidAlgebra.single ((M : ℤ) * ((n : ℤ) - N)) ((q.coeff n : K) * c ^ ((n : ℤ) - N)), ?_, ?_⟩
  · rw [map_sum]
    simp_rw [laurentEval_single]
    have e : x = (μ ^ M * i c) ^ (-(N : ℤ)) * ((μ ^ M * i c) ^ N * x) := by
      rw [← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hu), one_mul]
    rw [e, hq, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have e2 : (μ ^ M * i c) ^ (-(N : ℤ)) * (μ ^ M * i c) ^ n = (μ ^ M * i c) ^ ((n : ℤ) - N) := by
      rw [← zpow_natCast (μ ^ M * i c) n, ← zpow_add₀ hu]; ring_nf
    calc i ((q.coeff n : K) * c ^ ((n : ℤ) - N)) * μ ^ ((M : ℤ) * ((n : ℤ) - N))
        = i (q.coeff n : K) * (i (c ^ ((n : ℤ) - N)) * μ ^ ((M : ℤ) * ((n : ℤ) - N))) := by
          rw [map_mul]; ring
      _ = i (q.coeff n : K) * ((μ ^ M * i c) ^ (-(N : ℤ)) * (μ ^ M * i c) ^ n) := by
          rw [e2, pow_mul_apply_zpow]
      _ = (μ ^ M * i c) ^ (-(N : ℤ)) * (i (q.coeff n : K) * (μ ^ M * i c) ^ n) := by ring
      _ = _ := rfl
  · rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Subalgebra.sum_mem _ fun n _ => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
      have h0 : (n : ℤ) - N = 0 := (mul_eq_zero.1 h).resolve_left hM'
      rw [h0, zpow_zero, mul_one]
      exact (q.coeff n).2
    · exact C.zero_mem

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.WeightGenerators
