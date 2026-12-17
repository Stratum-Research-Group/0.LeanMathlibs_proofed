import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ExtensionByClosureHomogeneity
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExtensionByClosure
universe u
variable (k : Type u) [CommRing k]

theorem extensionByClosure_of_properties (hB : ChartAxioms k) (hG : GradingProperties k) (hVr : VarietyProperties k) : ExtensionByClosure k := by
  intro K _ _ _ V W J hW hV hJ
  exact ⟨isCoherentIdeal_extendByClosure hB hVr hV hJ W, fun R hR => extendByClosure_eq_of_mem hB hVr hV hJ hR,
    fun π hπ hcos => isCosupportedIn_extendByClosure hB hVr hV hJ hW hπ hcos,
    fun G _ hGV hGJ => isHomogeneousIdeal_extendByClosure hB hG hVr hV hJ W hGV hGJ⟩
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
