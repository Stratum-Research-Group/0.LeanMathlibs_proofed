import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteLocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

namespace LocalResolutionPropertyOfComplete

theorem specMap_base_closedPoint_of_surjective {R A : Type u} [CommRing R] [IsLocalRing R] [CommRing A] [IsLocalRing A]
    (φ : R →+* A) (hφ : Function.Surjective φ) :
    (Spec.map (CommRingCat.ofHom φ)).base (closedPoint A) = closedPoint R := by
  have : IsLocalHom φ := IsLocalHom.of_surjective φ hφ
  have : IsLocalHom (CommRingCat.ofHom φ).hom := by simpa using this
  exact Spec_closedPoint

end LocalResolutionPropertyOfComplete

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
