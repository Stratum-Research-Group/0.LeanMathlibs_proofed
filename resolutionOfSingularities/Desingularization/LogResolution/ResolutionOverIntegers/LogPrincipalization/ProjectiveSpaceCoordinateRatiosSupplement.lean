import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ProjectiveSpaceCoordinateRatios
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ResolutionOverIntegersInputs
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ProjectiveSpaceCoordinateRatiosSupplement
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
section
universe u

section
attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (N : ℕ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ProjectiveCoordinates.intLocalizationAtPrime_ringHom_ext (p : ℕ) [Fact p.Prime] {S : Type*} [Semiring S] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S) : f = g := by
  refine IsLocalization.ringHom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) ?_
  have hZ := RingHom.ext_int
    ((f.comp (algebraMap (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).comp (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom)
    ((g.comp (algebraMap (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).comp (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom)
  ext x
  obtain ⟨n⟩ := x
  exact RingHom.congr_fun hZ n

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ProjectiveSpaceCoordinateRatiosSupplement
