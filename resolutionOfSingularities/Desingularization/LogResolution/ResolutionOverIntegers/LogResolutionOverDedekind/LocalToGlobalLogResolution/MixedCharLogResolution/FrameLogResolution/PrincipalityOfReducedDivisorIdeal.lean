import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrimeElementsIn
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrimeElementLocalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem reducedDivisorIdealIsPrincipal : ReducedDivisorIdealIsPrincipal.{u} p := by
  intro K _ _ _ F _hF m D hD W hW hsnc huniq R hR
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  have hV := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  obtain ⟨hWv, -, -, -, -, hiff⟩ := hM.var hW
  by_cases hex : ∃ O ∈ D 0, R ≤ O
  · obtain ⟨O, hO, hRO⟩ := hex
    obtain ⟨hOX, hdvr, h1O⟩ := (hD.1 0).2 O hO
    have hOW : O ∈ W := ((hiff O).2 ⟨hOX, h1O⟩).1
    obtain ⟨A, hA, hRA, -⟩ := exists_isNormalAffineChart_mem_spec hWv hR
    have hpt : IsChartPoint R := ⟨A, hA, hRA⟩
    have : IsRegularLocalRing R := by
      by_cases h1 : (1 : K) ∈ pullback F.X F.π R
      · obtain ⟨hRX, h1R⟩ := (hiff R).1 ⟨hR, h1⟩
        exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isRegularLocalRingOfSnc (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K _ R hpt (hD.2 R hRX h1R).1
      · exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isRegularLocalRingOfSnc (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K _ R hpt (hsnc R hR h1).1
    have : IsNoetherianRing O := hdvr.2.1
    obtain ⟨x, hxR, hx0, hxO, hiffx⟩ := exists_nonUnitsIn_inter_eq_spanIn_singleton hWv hR hOW hdvr.1 hdvr.2.2 hRO
    refine ⟨x, hxR, hx0, ?_, ?_⟩
    · ext z
      rw [← hiffx]
      constructor
      · rintro ⟨hz, hall⟩
        exact ⟨hz, hall O hO hRO⟩
      · rintro ⟨hz, hzO⟩
        refine ⟨hz, fun O' hO' hRO' => ?_⟩
        by_cases e : O' = O
        · rw [e]
          exact hzO
        · exact absurd ⟨hRO, hRO'⟩ (huniq R hR O hO O' hO' (Ne.symm e))
    · intro W' hW' S hS hdom
      obtain ⟨hW'v, -, -, hqW', -, hiff'⟩ := hM.var hW'
      have hoff : ∀ T ∈ W', (1 : K) ∈ pullback F.X F.π T → T ∈ W := fun T hT h1 =>
        ((hiff T).2 ((hiff' T).1 ⟨hT, h1⟩)).1
      have hπS : pullback F.X F.π S ⊆ S := pullback_subset F.var F.idl S
      have hIS : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D S ⊆ S := fun z hz => hz.1
      refine spanIn_subset_radicalIn_of_forall_prime (G := {f | ∃ a ∈ pullback F.X F.π S, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D S, f = a * b}) ?_ (hdom.1 hxR) ?_
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        exact S.mul_mem (hπS ha) (hIS hb)
      · rintro P hP hxP _ ⟨a, ha, b, hb, rfl⟩
        have e : (⟨a * b, S.mul_mem (hπS ha) (hIS hb)⟩ : S) = ⟨a, hπS ha⟩ * ⟨b, hIS hb⟩ := rfl
        by_cases haP : (⟨a, hπS ha⟩ : S) ∈ P
        · exact e ▸ P.mul_mem_right _ haP
        · obtain ⟨hSO, hmem⟩ := le_and_nonUnitsIn_subset_of_mem_prime hV hI hWv hW'v hqW'.1 hoff hR hS hdom.1 hRO hxR
            (fun z hz hzO => (hiffx z).1 ⟨hz, hzO⟩) P hP hxP ha (hπS ha) haP
          have hbP := hmem ⟨b, hIS hb⟩ (hb.2 O (Set.mem_iUnion.2 ⟨0, hO⟩) hSO)
          exact e ▸ P.mul_mem_left _ hbP
  · refine ⟨1, R.one_mem, one_ne_zero, ?_, ?_⟩
    · ext z
      constructor
      · rintro ⟨hz, -⟩
        exact mem_spanIn_singleton_iff.2 ⟨z, hz, by ring⟩
      · intro hz
        obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hz
        exact ⟨by simpa using hr, fun O hO hRO => absurd ⟨O, hO, hRO⟩ hex⟩
    · intro W' hW' S hS hdom f hf
      have hπS : pullback F.X F.π S ⊆ S := pullback_subset F.var F.idl S
      have hG : {f | ∃ a ∈ pullback F.X F.π S, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D S, f = a * b} ⊆ S := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact S.mul_mem (hπS ha) hb.1
      exact ⟨Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization.spanIn_subset hG hf, 0, by rw [pow_zero]; exact mem_spanIn_singleton_self 1⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
