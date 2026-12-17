import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DehomogenizedJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationCenterIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FormPlusPowIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open scoped Pointwise

theorem aeval_mul_of_isHomogeneous {σ R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {D : MvPolynomial σ R} {e : ℕ}
    (hD : D.IsHomogeneous e) (c : A) (a : σ → A) :
    MvPolynomial.aeval (fun i => c * a i) D = c ^ e * MvPolynomial.aeval a D := by
  conv_lhs => rw [D.as_sum]
  conv_rhs => rw [D.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  have hdeg := hD (MvPolynomial.mem_support_iff.mp hd)
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hsum : (∑ i ∈ d.support, d i) = e := by
    rw [← hdeg]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hsum]
  ring

section
variable {K : Type*} [Field K]

theorem pow_subset_of_subset {k : Type*} [CommRing k] [Algebra k K] {A : Subalgebra k K} {T : Set K} (hT : T ⊆ (A : Set K)) :
    ∀ n : ℕ, T ^ n ⊆ (A : Set K)
  | 0 => by
    rw [pow_zero]
    rintro x rfl
    exact A.one_mem
  | n + 1 => by
    rw [pow_succ]
    rintro x ⟨a, ha, b, hb, rfl⟩
    exact A.mul_mem (pow_subset_of_subset hT n ha) (hT hb)

theorem pow_mem_pow {T : Set K} {g : K} (hg : g ∈ T) : ∀ n : ℕ, g ^ n ∈ T ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact Set.mul_mem_mul (pow_mem_pow hg n) hg

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FormPlusPowIdeal
