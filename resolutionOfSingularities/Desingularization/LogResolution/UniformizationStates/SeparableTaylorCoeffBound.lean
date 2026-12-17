import Desingularization.LogResolution.UniformizationStates.GaussBound
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] {n : ℕ}

theorem isGaussBoundedBy_taylor_term (v : Valuation K ℝ≥0) {Λ : ℝ} (hΛ : 0 ≤ Λ) (τ : Fin n → K)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (φ : K →ₐ[k] PowerSeries P) (δ : Fin n → PowerSeries P)
    (c0 : ℝ≥0) (hφb : ∀ h, IsGaussBoundedBy Λ (φ h) (v h)) (hδb : ∀ i, IsGaussBoundedBy Λ (δ i) (c0 * v (τ i)))
    (g : K) (d : Fin n →₀ ℕ) :
    IsGaussBoundedBy Λ (φ (coeff d (T g)) * d.prod fun i e => δ i ^ e)
      (((c0 ^ d.degree * (v (coeff d (T g)) * ∏ i, v (τ i) ^ d i) : ℝ≥0) : ℝ)) := by
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have h1 := isGaussBoundedBy_mul hΛ (by positivity) (Finset.prod_nonneg fun i _ => by positivity)
    (hφb (coeff d (T g)))
    (isGaussBoundedBy_prod hΛ Finset.univ (fun i => δ i ^ d i) (fun i => ((c0 : ℝ) * v (τ i)) ^ d i)
      (fun i => by positivity) (fun i => isGaussBoundedBy_pow hΛ (by positivity) (hδb i) _))
  refine isGaussBoundedBy_mono h1 (le_of_eq ?_)
  rw [Finsupp.degree_eq_sum]
  push_cast
  rw [← Finset.prod_pow_eq_pow_sum]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib]
  ring

end
end Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs
