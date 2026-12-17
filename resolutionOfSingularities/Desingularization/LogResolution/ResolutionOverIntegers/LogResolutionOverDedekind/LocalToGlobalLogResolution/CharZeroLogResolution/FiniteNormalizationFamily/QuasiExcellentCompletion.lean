import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.CharZeroResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionRingEquivInvariance
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem regularCompletionMapOfQuasiExcellent : RegularCompletionMapOfQuasiExcellent.{u} := by
  intro A _ _ hA
  have H : (maximalIdeal A).primeCompl ≤ IsUnit.submonoid A := by
    intro x hx
    by_contra hu
    exact hx ((mem_maximalIdeal x).2 hu)
  let e : A ≃+* Localization.AtPrime (maximalIdeal A) :=
    (IsLocalization.atUnits A (maximalIdeal A).primeCompl
      (S := Localization.AtPrime (maximalIdeal A)) H).toRingEquiv
  exact CohenStructureAndGRings.ExistsBlowupRegularAtCharZeroPoints.completionRegularInvariantOfRingEquiv _ _ e.symm (hA.2.1 (maximalIdeal A))

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
