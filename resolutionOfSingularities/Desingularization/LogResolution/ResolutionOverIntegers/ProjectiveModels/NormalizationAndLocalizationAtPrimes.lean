import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ResolutionOverIntegersInputs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution

open Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange

noncomputable abbrev intToLocalizationAtPrime (p : ℕ) [Fact p.Prime] : uliftInt.{u} ⟶ CommRingCat.of (intLocalizationAtPrime.{u} p) :=
  CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) (intLocalizationAtPrime.{u} p))

def RegularLocalRingIsNormalDomain : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsRegularLocalRing R],
    IsDomain R ∧ IsIntegrallyClosed R

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution
