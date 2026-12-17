import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime

universe u

theorem eq_zero_of_prod_zpow_ne_zero {M : Type u} [Field M] {n : ℕ} (f : Fin n → M) (e : Fin n → ℤ)
    (h : (∏ i, f i ^ e i) ≠ 0) (i : Fin n) (hi : f i = 0) : e i = 0 := by
  by_contra he
  apply h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hi, zero_zpow _ he]

theorem prod_zpow_add {M : Type u} [Field M] {n : ℕ} (f : Fin n → M) (e e' : Fin n → ℤ)
    (h : (∏ i, f i ^ e i) ≠ 0) (h' : (∏ i, f i ^ e' i) ≠ 0) :
    (∏ i, f i ^ (e i + e' i)) = (∏ i, f i ^ e i) * ∏ i, f i ^ e' i := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hf : f i = 0
  · rw [eq_zero_of_prod_zpow_ne_zero f e h i hf, eq_zero_of_prod_zpow_ne_zero f e' h' i hf]
    simp
  · exact zpow_add₀ hf _ _

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
