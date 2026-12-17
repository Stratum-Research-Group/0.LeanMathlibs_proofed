import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ChartIsoOfFunctionField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ProjectiveNormalizationProperties
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.FiniteNormalization

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure DirectSum HomogeneousLocalization Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable (p : ℕ) [Fact p.Prime] {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [CharP (ResidueField A) p] {N : ℕ} {i : Fin (N + 1)} {K : Type u} [Field K] [Algebra A K]
  {ρ : Away (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.totalDegreeGrading A N) (MvPolynomial.X i) →+* K}

theorem range_le_homogeneousIntegralClosure : (toUnivariatePolynomial i ρ).range ≤ homogeneousIntegralClosure (univariateGrading A K) (toUnivariatePolynomial i ρ).range := by
  rintro _ ⟨x, rfl⟩
  exact map_mem_homogeneousIntegralClosure (toUnivariatePolynomial i ρ) (toUnivariatePolynomial_mem i ρ) x

theorem exists_decompose_zero_inclusion_eq_algebraMap (s : (toUnivariatePolynomial i ρ).range) : ∃ r : A,
    (decompose (homogeneousIntegralClosureGrading (univariateGrading A K) (toUnivariatePolynomial i ρ).range) (Subalgebra.inclusion range_le_homogeneousIntegralClosure s) 0 :
      homogeneousIntegralClosure (univariateGrading A K) (toUnivariatePolynomial i ρ).range) = algebraMap A _ r := by
  obtain ⟨x, hx⟩ := s.2
  have e : Subalgebra.inclusion range_le_homogeneousIntegralClosure s = toHomogeneousIntegralClosure (toUnivariatePolynomial i ρ) (toUnivariatePolynomial_mem i ρ) x :=
    Subtype.ext (by rw [coe_toHomogeneousIntegralClosure]; exact hx.symm)
  refine ⟨MvPolynomial.coeff 0 x, ?_⟩
  rw [e, ← GradedRingHom.map_directSumDecompose]
  apply Subtype.ext
  rw [coe_toHomogeneousIntegralClosure]
  have h0 : (decompose (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.totalDegreeGrading A N) x 0 : MvPolynomial (Fin (N + 1)) A) =
      MvPolynomial.C (MvPolynomial.coeff 0 x) := by
    rw [← MvPolynomial.homogeneousComponent_zero]
    exact MvPolynomial.decomposition.decompose'_apply x 0
  rw [h0, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.FiniteNormalization
