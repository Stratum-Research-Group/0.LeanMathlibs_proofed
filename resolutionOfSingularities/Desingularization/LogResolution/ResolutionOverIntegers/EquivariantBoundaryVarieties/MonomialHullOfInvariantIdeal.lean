import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialHullCoherence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem monomialHullIsCoherentMonomial_of_monomialIdealInvariant (k : Type u) [CommRing k] (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hM : ModelProperties k)
    (_hG : GradingProperties k) (hm0 : MonomialIdealIntersectColonPrime k) (hm1 : MonomialExpansionMinimalExponents k) (hMI : MonomialIdealInvariant k) : MonomialHullIsCoherentMonomial k := by
  intro K _ _ _ j F W V I hW hVW hsnc hIV hcos
  refine ⟨fun R hR C hs => MonomialHull.monomialHull_eq_monomialHullInChart F hm1 hVW hIV hR C hs,
    MonomialHull.isCoherentIdeal_monomialHull hB hV hI hM hm0 hm1 F hW hVW hsnc hIV,
    MonomialHull.isCosupportedIn_monomialHull F hm1 hVW hsnc hIV hcos,
    fun R hR => ⟨(MonomialHull.isMonomialIdealAt_monomialHull F hm1 hVW hsnc hIV hR).1, (MonomialHull.isMonomialIdealAt_monomialHull F hm1 hVW hsnc hIV hR).2.1⟩,
    fun hVinv _ => hMI K j F W V _ hW hVW hVinv (fun R hR => ?_)
      (MonomialHull.isCoherentIdeal_monomialHull hB hV hI hM hm0 hm1 F hW hVW hsnc hIV)
      (fun R hR => (MonomialHull.isMonomialIdealAt_monomialHull F hm1 hVW hsnc hIV hR).1)⟩
  obtain ⟨C, -⟩ := hsnc R hR
  exact ⟨C⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
