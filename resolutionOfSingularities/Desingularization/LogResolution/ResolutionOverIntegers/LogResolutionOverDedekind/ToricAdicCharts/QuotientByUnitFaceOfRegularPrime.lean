import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.RegularToricPrimeAtUnitLocus
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.LocalizedMonomial
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.UnitFaceQuotient

theorem quotientByUnitFaceFree_of_existsRegularToricPrime (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hC : ExistsRegularToricPrimeAtUnitLocus Λ) : QuotientByUnitFaceFree Λ := by
  intro p _ κ _ _ red ee m₀ sb tb ph hB K _ _ _ π m D V A r Q e α β hnu hV hAV T hBd hU R hR hαR hCS u hu hRu hαu
  obtain ⟨c, 𝔭, h𝔭, hreg, hiff⟩ := hC p κ red ee m₀ sb tb ph hB K π D V A Q e α β hnu hV hAV T hBd hU R hR hαR hCS
    u hu hRu hαu
  obtain ⟨n, t, φ, ht, hφ, hφu, hδ, hdec⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.quotientByFaceFreeOfRegular_of_hasBasis.{u} ULiftInt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FaceDerivations.quotientByFaceHasBasisOfRegular.{u} ULiftInt)
      Q 𝔭 T.toric hreg
  refine ⟨n, t, φ, ht, hφ, fun i q hq hqu => hφu i q hq ((hiff q hq).2 hqu), hδ, fun a ha => ?_⟩
  obtain ⟨d, f₁, f₂, h₁, h₂, hu₁, hu₂, hs⟩ := hdec a ha
  exact ⟨d, f₁, f₂, h₁, h₂, (hiff f₁ h₁).1 hu₁, (hiff f₂ h₂).1 hu₂, hs⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.UnitFaceQuotient
