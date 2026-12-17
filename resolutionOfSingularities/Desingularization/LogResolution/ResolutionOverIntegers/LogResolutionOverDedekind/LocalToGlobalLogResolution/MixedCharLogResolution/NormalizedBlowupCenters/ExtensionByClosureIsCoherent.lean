import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ExtensionByClosureHomogeneity
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ExtendByClosureIsCoherent
universe u
variable (k : Type u) [CommRing k]

theorem extendByClosureIsCoherent_of_axioms (hB : SpecAxioms k) (hG : TorusGradingAxioms k) (hVr : NormalVarietyAxioms k) : ExtendByClosureIsCoherent k := by
  intro K _ _ V W J hW hV hJ
  exact ⟨isCoherentIdeal_extendByClosure hB hVr hV hJ W, fun R hR => extendByClosure_eq_of_mem hB hVr hV hJ hR,
    fun π hπ hcos => isCosupportedIn_extendByClosure hB hVr hV hJ hW hπ hcos,
    fun G _ hGV hGJ => isHomogeneousIdeal_extendByClosure hB hG hVr hV hJ W hGV hGJ⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
