import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution

open Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange

namespace LocalizationAtPrimePoint

variable (p : ℕ) [Fact p.Prime]

instance instFlatSpecMapToLocalizationAtPrime : Flat (Spec.map (intToLocalizationAtPrime.{u} p)) := by
  rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom]
  exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (intLocalizationAtPrime.{u} p) (intPrimeToSubmonoid.{u} p))

instance instIsPreimmersionSpecMapToLocalizationAtPrime : IsPreimmersion (Spec.map (intToLocalizationAtPrime.{u} p)) :=
  IsPreimmersion.of_isLocalization (intPrimeToSubmonoid.{u} p) (S := intLocalizationAtPrime.{u} p)

end LocalizationAtPrimePoint

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution
