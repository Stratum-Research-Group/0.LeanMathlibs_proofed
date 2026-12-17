import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DominatingValuationSubalgebra
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart

theorem prod_pow_eq_monomial_mul_prod {M : Type*} [CommMonoid M] {n n' : ℕ} (xs : Finset (Fin n)) (α : Fin n → ℕ)
    (hα : ∀ i ∉ xs, α i = 0) (a : Fin n → Fin n' → ℕ) (z : Fin n' → M) (u y : Fin n → M)
    (hy : ∀ i ∈ xs, y i = (∏ l, z l ^ a i l) * u i) :
    ∏ i, y i ^ α i = (∏ l, z l ^ (∑ i ∈ xs, α i * a i l)) * ∏ i ∈ xs, u i ^ α i := by
  rw [← Finset.prod_subset (Finset.subset_univ xs) (fun i _ hi => by rw [hα i hi, pow_zero])]
  rw [Finset.prod_congr rfl (fun i hi => by rw [hy i hi])]
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  congr 1
  simp_rw [← Finset.prod_pow, ← pow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl (fun l _ => ?_)
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart
