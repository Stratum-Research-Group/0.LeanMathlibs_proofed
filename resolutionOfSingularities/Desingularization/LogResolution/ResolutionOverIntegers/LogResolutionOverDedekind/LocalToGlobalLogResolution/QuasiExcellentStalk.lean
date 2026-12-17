import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalLogResolutionWithDivisorsDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalizationQuasiExcellent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionRingEquivInvariance
open AlgebraicGeometry

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

theorem isQuasiExcellentRingStalkOfIsQuasiExcellent : IsQuasiExcellentRingStalkOfIsQuasiExcellent.{u} := by
  intro X hX x
  obtain ⟨U, hxU, hQE⟩ := hX x
  let : Algebra Γ(X, U.1) (X.presheaf.stalk x) := (X.presheaf.germ U.1 x hxU).hom.toAlgebra
  have := U.2.isLocalization_stalk ⟨x, hxU⟩
  exact CohenStructureAndGRings.ExistsBlowupRegularAtCharZeroPoints.localizationPreservesQuasiExcellent_of_completionRegular CohenStructureAndGRings.ExistsBlowupRegularAtCharZeroPoints.completionRegularInvariantOfRingEquiv Γ(X, U.1) (X.presheaf.stalk x)
    (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl hQE

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
