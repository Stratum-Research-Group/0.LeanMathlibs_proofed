import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogenizationAndExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistLiftIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound
open MvPolynomial

theorem aeval_mem_subalgebra {Λ KY : Type*} [CommRing Λ] [CommRing KY] [Algebra Λ KY] {σ : Type*} (η : Subalgebra Λ KY)
    (x : σ → KY) (hx : ∀ i, x i ∈ η) (D : MvPolynomial σ Λ) : aeval x D ∈ η := by
  induction D using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact η.algebraMap_mem a
  | add f g hf hg =>
    rw [map_add]
    exact η.add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul, aeval_X]
    exact η.mul_mem hf (hx i)

theorem exists_exp_neg_nat_lt {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, Real.exp (-(m : ℝ)) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨n, lt_of_le_of_lt ?_ hn⟩
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (n : ℝ)])

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound
