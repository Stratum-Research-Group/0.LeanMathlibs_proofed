import Desingularization.MathlibCompat.PolynomialCoefficients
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
namespace EtaleGradedChartConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {n : ℕ} (G : TorusGrading k K n)

theorem pow_mem_piece {l : Fin n → ℤ} {x : K} (hx : x ∈ G.pc l) : ∀ m : ℕ, x ^ m ∈ G.pc (m • l)
  | 0 => by simpa using G.one
  | m + 1 => by
    rw [pow_succ, succ_nsmul]
    exact G.mul _ _ _ _ (pow_mem_piece hx m) hx

theorem prod_mem_piece {ι : Type*} (s : Finset ι) (x : ι → K) (l : ι → Fin n → ℤ) (h : ∀ i ∈ s, x i ∈ G.pc (l i)) :
    (∏ i ∈ s, x i) ∈ G.pc (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact G.mul _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem map_mem_piece_of_isWeightedHomogeneous {Λ σ : Type*} [CommRing Λ] (w : σ → (Fin n → ℤ)) (χ : MvPolynomial σ Λ →+* K)
    (hC : ∀ c, χ (MvPolynomial.C c) ∈ G.pc 0) (hX : ∀ v, χ (MvPolynomial.X v) ∈ G.pc (w v))
    {a : MvPolynomial σ Λ} {e : Fin n → ℤ} (ha : MvPolynomial.IsWeightedHomogeneous w a e) : χ a ∈ G.pc e := by
  classical
  rw [a.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hw : Finsupp.weight w m = e := ha (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have h2 : (∏ v ∈ m.support, χ (MvPolynomial.X v ^ m v)) ∈ G.pc (∑ v ∈ m.support, m v • w v) :=
    prod_mem_piece G _ _ _ fun v _ => by rw [map_pow]; exact pow_mem_piece G (hX v) _
  have h3 := G.mul _ _ _ _ (hC (MvPolynomial.coeff m a)) h2
  rw [zero_add] at h3
  convert h3 using 2
  rw [← hw, Finsupp.weight_apply, Finsupp.sum]
end

end EtaleGradedChartConstruction
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
