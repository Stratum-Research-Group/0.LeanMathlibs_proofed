import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.WeakJacobianLinearCriterion
open Polynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero

section
variable {R : Type u} [CommRing R]

theorem sum_fin_C_coeff_mul_X_pow_eq (p : R[X]) (N : ℕ) (hN : ∀ n, N ≤ n → p.coeff n = 0) :
    ∑ i : Fin N, C (p.coeff i) * X ^ (i : ℕ) = p := by
  ext n
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hn : n < N
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h.symm)
    · simp
  · rw [hN n (not_lt.1 hn)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    intro h
    exact hn (h ▸ i.2)

theorem exists_not_mem_mul_mem_sq_of_coeff_mem {ι : Type} (d : ι → IntDerivation R) (Q : Ideal R[X]) [Q.IsPrime] (hq : WeakJacobianConditionAt d (Q.comap C))
    (y : R[X]) (hy : ∀ n, y.coeff n ∈ Q.comap C) (hdy : ∀ k, (polynomialCoeffDer (d k)).1 y ∈ Q) :
    ∃ t ∉ Q, t * y ∈ Q ^ 2 := by
  have : (Q.comap C).IsPrime := Ideal.comap_isPrime C Q
  have hN : ∀ n, y.natDegree + 1 ≤ n → y.coeff n = 0 :=
    fun n hn => coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨t, ht, h⟩ := exists_not_mem_mul_sum_mem_sq_of_weakJacobianConditionAt C d (Q.comap C) hq Q rfl (y.natDegree + 1) (fun i => y.coeff i)
    (fun i => X ^ (i : ℕ)) (fun i => hy i) (fun k => by
      have := sum_fin_C_coeff_mul_X_pow_eq ((polynomialCoeffDer (d k)).1 y) (y.natDegree + 1) (fun n hn => by
        rw [coeff_polynomialCoeffDer, hN n hn, map_zero])
      simp only [coeff_polynomialCoeffDer] at this
      rw [this]
      exact hdy k)
  exact ⟨t, ht, by rwa [sum_fin_C_coeff_mul_X_pow_eq y _ hN] at h⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition
