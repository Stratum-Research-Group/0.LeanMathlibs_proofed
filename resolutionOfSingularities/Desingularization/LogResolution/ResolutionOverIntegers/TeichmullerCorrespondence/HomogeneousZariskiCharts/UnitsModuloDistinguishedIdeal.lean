import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductOverZariskiChart
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FinitePresentation
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.HomogeneousPrincipalOpensBasis
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace DistinguishedQuotientUnits

theorem prod_pow_eq_of_equiv {M : Type*} [CommMonoid M] {n n' : ℕ} (xs : Finset (Fin n)) (xs' : Finset (Fin n'))
    (α : Fin n → ℕ) (α' : Fin n' → ℕ) (hα : ∀ i ∉ xs, α i = 0) (hα' : ∀ i ∉ xs', α' i = 0)
    (e : xs ≃ xs') (f : Fin n → M) (f' : Fin n' → M)
    (he : ∀ i : xs, f i.1 = f' (e i).1 ∧ α i.1 = α' (e i).1) :
    ∏ i, f i ^ α i = ∏ i, f' i ^ α' i := by
  rw [← Finset.prod_subset (Finset.subset_univ xs) (fun i _ hi => by rw [hα i hi, pow_zero]),
    ← Finset.prod_subset (Finset.subset_univ xs') (fun i _ hi => by rw [hα' i hi, pow_zero]),
    ← Finset.prod_coe_sort xs, ← Finset.prod_coe_sort xs']
  exact Fintype.prod_equiv e _ _ (fun i => by rw [(he i).1, (he i).2])

end DistinguishedQuotientUnits
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
