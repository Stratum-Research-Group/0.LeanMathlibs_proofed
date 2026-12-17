import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SncBoundaryIdealSucc
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem sncDivisorTailOfPrincipal : SncDivisorTailOfPrincipal.{u} p := by
  intro K _ _ _ F m D _ hD W hW R hR hSP
  obtain ⟨⟨hsnc, hsub⟩, hprinc⟩ := hSP
  refine ⟨?_, fun i => hsub i.succ⟩
  have hMo := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  have hWv : IsNormalVariety W := (hMo.var hW).1
  have hpt : IsChartPoint R := by
    obtain ⟨A, hA, hRA, -⟩ := exists_isNormalAffineChart_mem_spec hWv hR
    exact ⟨A, hA, hRA⟩
  obtain ⟨J, -, rfl⟩ := hW
  obtain ⟨R0, hR0X, -, -, -, -, -, -, hdom⟩ := hR
  by_cases hex : ∃ O ∈ D 0, R ≤ O ∧ O ∉ ⋃ i : Fin m, D i.succ
  · obtain ⟨O, hO0, hRO, hOn⟩ := hex
    obtain ⟨g, hg⟩ := hprinc
    exact isSncAt_boundaryIdealWithDivisors_succ_of_isSncAt F.var F.idl D (fun i => (hD.1 i).1) (fun i O hO => (hD.1 i).2 O hO) hpt hR0X hdom hsnc
      (hsub 0) hg hO0 hRO hOn
  · push Not at hex
    have e : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (fun i => D i.succ) R := by
      apply Set.Subset.antisymm (DivisorReindexing.allDivisorsIdeal_subset_tail D R)
      rintro f ⟨hf, H⟩
      refine ⟨hf, fun O hO hRO => ?_⟩
      rcases mem_zero_or_mem_iUnion_succ hO with h0 | h0
      · exact H O (hex O h0 hRO) hRO
      · exact H O h0 hRO
    exact DivisorReindexing.isSncAt_congr (by unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul; rw [e]) hsnc

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
