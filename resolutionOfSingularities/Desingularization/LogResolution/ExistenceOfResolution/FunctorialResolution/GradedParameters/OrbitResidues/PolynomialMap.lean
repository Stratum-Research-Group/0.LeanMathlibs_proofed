import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.HomogeneousSpan
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.DegreeZeroLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.PolynomialMap
open IsLocalRing Polynomial

universe u

section

section

variable {A : Type u} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜] (𝔭 : Ideal A) [𝔭.IsPrime]
  (R : Type u) [CommRing R] [Algebra A R] [IsLocalization.AtPrime R 𝔭]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.polynomialMap (u : A) : (ResidueField (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.DegreeZeroLocalization 𝒜 𝔭))[X] →+* R ⧸ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.homogeneousElementsSpan 𝒜 𝔭).map (algebraMap A R) :=
  Polynomial.eval₂RingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.residueFieldMap 𝒜 𝔭 R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.quotientMap 𝒜 𝔭 R u)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.polynomialMap_apply (u : A) (F : (ResidueField (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.DegreeZeroLocalization 𝒜 𝔭))[X]) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.polynomialMap 𝒜 𝔭 R u F = F.eval₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.residueFieldMap 𝒜 𝔭 R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.quotientMap 𝒜 𝔭 R u) := rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.PolynomialMap
