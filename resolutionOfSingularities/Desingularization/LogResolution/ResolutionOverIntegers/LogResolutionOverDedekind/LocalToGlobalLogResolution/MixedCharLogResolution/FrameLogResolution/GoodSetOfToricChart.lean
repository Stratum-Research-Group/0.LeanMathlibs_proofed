import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueCharInBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GoodChartSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelTube
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpenPullback
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenToricChart
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem goodSetOfSncOpenInModel_of_toricChart (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : GoodSetOfSncOpenInModel.{u} p := by
  intro K _ _ _ F m D hF hD W V hW hVW hne hsnc
  obtain ⟨J, hJ, rfl⟩ := hW
  have hWv : IsNormalVariety (normalizedBlowup F.X J) :=
    ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupIsVariety p) K 0 F F.X J F.var F.inv hJ.1 hJ.2.1).1
  have hVv : IsNormalVariety V := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.openSubsetIsVariety p K V _ hWv hVW hne
  have hOver : LiesOver V F.X := fun R hR => by
    obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := hVW.1 hR
    exact ⟨R0, hR0, hdom⟩
  have hmodel : F.IsBlowupModel (normalizedBlowup F.X J) := ⟨J, hJ, rfl⟩
  have hπQ : F.IsAdmissibleIdeal F.X F.π :=
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties.isBlowupModel_space_and_isAdmissibleIdeal_boundaryIdeal (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupCalculus p) F).2
  have hQV : F.IsAdmissibleIdeal V (pullback F.X F.π) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.pullbackIsQIdeal p K 0 F _ V F.π hmodel hVW hπQ
  refine ⟨hF, hD, hVv, hOver, fun R hR => ?_⟩
  obtain ⟨hsncD, hprin⟩ := hsnc R hR
  have hGDP : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogRegularWithDivisorsPrincipal (pullback F.X F.π) D R := ⟨⟨hsncD.1.choose⟩, hprin⟩
  refine ⟨?_, hGDP⟩
  obtain ⟨A, hA, hRA, hAV⟩ := hVW.2 R hR
  refine ⟨⟨A, hA, hRA⟩, ?_⟩
  by_cases h1 : (1 : K) ∈ pullback F.X F.π R
  · exact Or.inl ⟨h1, hsncD⟩
  · right
    obtain ⟨S, hSf, hSA, -, hSgen⟩ := hQV.1 A hA hAV
    have hp : F.p = p := hF.1
    have hpu : ¬ IsUnit (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := by
      have h := F.p_nonunit; rwa [hp] at h
    have hpπ : ∀ R' ∈ spec A, (p : K) ∈ pullback F.X F.π R' := fun R' hR' => by
      have := OpenFrame.residueChar_mem_pullback F hOver (hAV hR')
      rwa [hp] at this
    have hex : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ExistsCentredShrunkChart (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := (Fact.out : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p)).ex
    obtain ⟨s, hs, hsR, α, β, hTC, hB, hαR, -⟩ := hex p.p p.κ p.red p.e p.m0 p.s p.parameters p.φ p.hB K (pullback F.X F.π) D A R S
      hpu hA hRA hSf ⟨hSA, hSgen⟩ hpπ
      (fun R' hR' i => ResidueCharacteristicBoundary.algebraMap_mem_pullback_boundaryIdeal_of_dominates F (hF.2.2.1 rfl) (hOver R' (hAV hR')) i) h1 hGDP (fun i => (hD.1 i).1)
      (fun i O hO => ((hD.1 i).2 O hO).2.1) hsncD.1.choose
    obtain ⟨hAc, hsp⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away hA hs hsR.2.1
    exact ⟨away A s, _, _, _, α, β, hAc, by rw [hsp]; exact ⟨hRA, hsR⟩, hTC, hB, hαR⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenToricChart
