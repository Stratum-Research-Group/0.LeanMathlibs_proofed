import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

def LocalizationPreservesQuasiExcellent : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (M : Submonoid A) [IsLocalization M B],
    IsQuasiExcellentCommRing A → IsQuasiExcellentCommRing B

def CompletionRegularInvariantOfRingEquiv : Prop :=
  ∀ (R R' : Type u) [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R'], (R ≃+* R') →
    IsRegularAlgebra R (LocalCompletion R) → IsRegularAlgebra R' (LocalCompletion R')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
