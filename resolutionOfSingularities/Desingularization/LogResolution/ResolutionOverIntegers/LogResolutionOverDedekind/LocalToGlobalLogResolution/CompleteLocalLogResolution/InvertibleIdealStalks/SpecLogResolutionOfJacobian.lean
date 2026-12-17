import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SchemeLogResolutionDefs
open Desingularization.LogResolution.JacobianResolution

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

theorem specHasLogResolution_of_jacobian (hA : ∀ (p : ℕ) [Fact p.Prime], ExistsFiniteTypeModelOfAdicCompletion.{u} p) (hC : SpecHasLogResolutionIffAdicCompletion.{u}) (hI : SpecHasLogResolutionOfRingEquiv.{u}) (hF : SpecHasLogResolutionOfFiniteType.{u}) :
    SpecHasLogResolutionOfJacobian.{u} := by
  intro p _ κ _ _ hκ m N l F Dr π M ι col hinj hD ht hj
  obtain ⟨D, _, _, _, π₀, ξ, hreg, e, he, hξ⟩ := hA p κ hκ m N l F Dr π M ι col hinj hD ht hj
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing κ D
  have : Finite ι := Finite.of_injective col hinj
  have h1 := (hC D π₀ ι ξ).1 (hF p κ D hκ π₀ ι ξ hreg)
  refine (hC _ _ ι _).2 (hI _ _ e.symm _ _ ι _ _ ?_ ?_ h1)
  · simpa using he.symm.map e.symm
  · intro i
    rw [← hξ i, RingEquiv.symm_apply_apply]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
