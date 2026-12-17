import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SncAtAway
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.RadicalOfDivisorIdealProduct
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.RegularSystemOfParametersOpenOfFrobeniusLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

theorem sncPrincipalLocusIsOpen (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : SncPrincipalLocusIsOpen.{u} p := by
  intro K _ _ _ F m D _ hDD W V hW hVW
  have hB := chartAxioms_of_isNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)
  have hMo := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  have hRs : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularSystemOfParametersOpen (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.regularSystemOfParametersOpen_of_frobeniusLiftBase p.hB
  obtain ⟨-, -, -, hQ, -, -⟩ := hMo.var hW
  refine ⟨fun R h => h.1, fun R hR => ?_⟩
  obtain ⟨hRV, ⟨hsnc, hsub⟩, g, hgR⟩ := hR
  obtain ⟨A, hA, hRA, hAV⟩ := hVW.2 R hRV
  obtain ⟨S₁, hS₁f, hS₁A, -, hsp⟩ := hQ.1 A hA (hAV.trans hVW.1)
  have hgen : IsGeneratedOn A (pullback F.X F.π) S₁ := ⟨hS₁A, hsp⟩
  have hDf : (⋃ i, D i).Finite := Set.finite_iUnion fun i => (hDD.1 i).1
  have hDv : ∀ O ∈ ⋃ i, D i, IsValuationSubalgebra O := by
    intro O hO
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hO
    exact ((hDD.1 i).2 O hi).2.1.1
  obtain ⟨U, hUf, hUA, s, hsA, hsu, hs⟩ := exists_radicalIn_idealMul_divisorIdeal_eq_spanIn hA hRA hDf hDv hS₁f hgen
  have hc := hB.away_chart hA hsA hsu.2.1
  have hRA₁ : R ∈ spec (away A s) := by rw [hc.2]; exact ⟨hRA, hsu⟩
  obtain ⟨s₂, hs₂A, hs₂u, hsnc'⟩ := exists_away_isSncAt_of_radicalIn_eq_spanIn hRs hc.1 hRA₁ hUf
    (fun x hx => LogRegularLocus.le_away A s (hUA hx)) (fun R' h => (hs R' h).2) hsnc
  obtain ⟨f, hfA, hfu, hf⟩ := LogRegularLocus.exists_away_forall_eq_spanIn_singleton hB hc.1 hRA₁ hS₁f
    (LogRegularLocus.isGeneratedOn_away hB hA hsA hsu.2.1 hgen) hgR
  have hmA : s₂ * f ∈ away A s := (away A s).mul_mem hs₂A hfA
  have hm0 : s₂ * f ≠ 0 := mul_ne_zero hs₂u.2.1 hfu.2.1
  have hc2 := hB.away_chart hc.1 hmA hm0
  have hc2s := hB.away_chart hc.1 hs₂A hs₂u.2.1
  have hc2f := hB.away_chart hc.1 hfA hfu.2.1
  refine ⟨away (away A s) (s₂ * f), hc2.1, by rw [hc2.2]; exact ⟨hRA₁, LogRegularLocus.isUnitIn_mul hs₂u hfu⟩,
    fun R' hR' => ?_⟩
  rw [hc2.2] at hR'
  obtain ⟨hR'A₁, hu⟩ := hR'
  have hR'A : R' ∈ spec A := by rw [hc.2] at hR'A₁; exact hR'A₁.1
  have hA₁R' : away A s ≤ R' := (hB.spec_iff.1 hR'A₁).2.1
  have hu₂ : IsUnitIn R' s₂ := LogRegularLocus.isUnitIn_of_isUnitIn_mul_left (hA₁R' hs₂A) (hA₁R' hfA) hu
  have huf : IsUnitIn R' f := LogRegularLocus.isUnitIn_of_isUnitIn_mul_left (hA₁R' hfA) (hA₁R' hs₂A) (by rw [mul_comm]; exact hu)
  have hN := (hs R' hR'A₁).1
  refine ⟨hAV hR'A, ⟨hsnc' R' (by rw [hc2s.2]; exact ⟨hR'A₁, hu₂⟩), fun i O hO O' hO' => ?_⟩,
    g, hf R' (by rw [hc2f.2]; exact ⟨hR'A₁, huf⟩)⟩
  exact hsub i ⟨hO.1, hN O (Set.mem_iUnion.2 ⟨i, hO.1⟩) hO.2⟩ ⟨hO'.1, hN O' (Set.mem_iUnion.2 ⟨i, hO'.1⟩) hO'.2⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
