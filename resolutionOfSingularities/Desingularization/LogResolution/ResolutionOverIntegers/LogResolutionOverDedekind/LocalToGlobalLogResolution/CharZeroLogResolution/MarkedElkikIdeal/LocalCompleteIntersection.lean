import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.CompleteIntersectionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.NewtonAlgebraization.SncIdealFamilyFlatDescent
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.SpecLogResolutionTorsionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.SpecLogResolutionAdicCompletion
open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

theorem localLogResolutionOfCompleteIntersection_of_algebraization (hA : CompletionAlgebraizationWithMarkedVariables.{u}) (hF : LocalLogResolutionOfFiniteType.{u}) : LocalLogResolutionOfCompleteIntersection.{u} := by
  have hC : SpecHasLogResolutionIffAdicCompletion.{u} := specHasLogResolutionIffAdicCompletion (isSncIdealFamilyMapIffOfFlat_of_invertible isInvertibleIdealMapIffOfFlat) isInvertibleIdealMapIffOfFlat
  have hI : SpecHasLogResolutionOfRingEquiv.{u} := specHasLogResolutionOfRingEquiv
  intro κ _ _ m N l F s π M ι col hinj hs ht hj
  obtain ⟨D, _, _, _, π₀, ξ, hreg, e, he, hξ⟩ := hA κ m N l F s π M ι col hinj hs ht hj
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing κ D
  have : Finite ι := Finite.of_injective col hinj
  have h1 := (hC D π₀ ι ξ).1 (hF κ D π₀ ι ξ hreg)
  refine (hC _ _ ι _).2 (hI _ _ e.symm _ _ ι _ _ ?_ ?_ h1)
  · simpa using he.symm.map e.symm
  · intro i
    rw [← hξ i, RingEquiv.symm_apply_apply]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
