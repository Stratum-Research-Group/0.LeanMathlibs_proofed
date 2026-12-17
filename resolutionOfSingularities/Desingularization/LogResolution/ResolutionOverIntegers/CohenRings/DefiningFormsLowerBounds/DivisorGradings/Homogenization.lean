import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DehomogenizedJacobian
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction MvPolynomial
universe u
section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem aeval_div_eq_div_pow_of_isHomogeneous {σ : Type*} (s : σ → K) (b : K) {F : MvPolynomial σ Λ} {d : ℕ}
    (hF : F.IsHomogeneous d) : aeval (fun i => s i / b) F = aeval s F / b ^ d := by
  classical
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.sum_div, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : (Finsupp.weight 1) m = d := hF (mem_support_iff.1 hm)
  have hdeg' : ∑ i ∈ m.support, m i = d := by
    rw [← hdeg, Finsupp.weight_apply]; simp [Finsupp.sum]
  rw [mul_div_assoc]
  congr 1
  simp only [Finsupp.prod, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hdeg']

theorem eval_dehomogenize_eq_aeval_div {N : ℕ} (s : Fin (N + 1) → K) (b : Fin (N + 1)) (hb : s b ≠ 0) (F : MvPolynomial (Fin (N + 1)) Λ) :
    evalAffineChart s b (dehomogenize b F) = aeval (fun i => s i / s b) F := by
  have : (evalAffineChart s b).comp (dehomogenize (Λ := Λ) b) = aeval (fun i => s i / s b) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, dehomogenize, aeval_X]
    refine Fin.succAboveCases b ?_ (fun k => ?_) i
    · simp [div_self hb]
    · simp [evalAffineChart]
  rw [← this]; rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation
