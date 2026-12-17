import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.MaximalIdealSpanPair
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem traceDivisorsFinite : TraceDivisorsFinite.{u} p := by
  intro K _ _ _ F hF m D hD hS O hO KH _ _ _ ρ hρ i
  have hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  have hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p
  obtain ⟨hOX, hODVR, hO1⟩ := (hD.1 0).2 O hO
  obtain ⟨⟨s, hsfin, -, hsch, hXeq⟩, -⟩ := F.var
  have hsX : ∀ A ∈ s, spec A ⊆ F.X := fun A hA => by
    rw [hXeq]
    exact Set.subset_biUnion_of_mem hA
  have hTfin : (⋃ A ∈ s, ⋃ O₂ ∈ D i.succ,
      (fun q : Ideal A => localizationAt A q) '' (centerIdeal A O ⊔ centerIdeal A O₂).minimalPrimes).Finite := by
    refine Set.Finite.biUnion hsfin fun A hA => Set.Finite.biUnion (hD.1 i.succ).1 fun O₂ _ => ?_
    have : IsNoetherianRing A := (hb.chart (hsch A hA)).1
    exact (Ideal.finite_minimalPrimes_of_isNoetherianRing A _).image _
  refine (hTfin.image (residueSubalgebra O ρ)).subset ?_
  rintro S ⟨R, hRX, hR1, hRO, ⟨O₂, hO₂, hne, hRO₂⟩, rfl, hdvr⟩
  refine ⟨R, ?_, rfl⟩
  have hR' := hRX
  rw [hXeq] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  have hAR : A ≤ R := RadiusTorsor.le_of_mem_spec hRA
  obtain ⟨q, hqp, hq, hRq, -⟩ := hb.atPrime hAR hRA
  refine Set.mem_iUnion₂.2 ⟨A, hA, Set.mem_iUnion₂.2 ⟨O₂, hO₂, q, ?_, hRq.symm⟩⟩
  obtain ⟨hO₂X, hO₂DVR, -⟩ := (hD.1 i.succ).2 O₂ hO₂
  have hpt : IsChartPoint R := ⟨A, hsch A hA, hRA⟩
  have : IsLocalRing R := isLocalRing_of_isChartPoint hpt
  have : IsNoetherianRing R := isNoetherianRing_of_isChartPoint hpt
  obtain ⟨⟨C, hC⟩, -⟩ := hD.2 R hRX hR1
  have hx := boundaryEquation_mem C hC
  have hOR : O ∈ spec R := hb.mid (hv.chart_mem F.var (hsX A hA) hOX (hAR.trans hRO)) hAR hRO
  have hO₂R : O₂ ∈ spec R :=
    hb.mid (hv.chart_mem F.var (hsX A hA) hO₂X (hAR.trans hRO₂)) hAR hRO₂
  have hloc := ((hb.spec_iff).1 hOR).2
  have hloc₂ := ((hb.spec_iff).1 hO₂R).2
  obtain ⟨a, ha, hka⟩ := exists_nonUnitsIn_iff_mem_span_boundaryEquation C hC hRO hloc hODVR.1
    (spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn p F D hRX hO hRO ((hb.spec_iff).1 hOR).1)
  obtain ⟨b, hb', hkb⟩ := exists_nonUnitsIn_iff_mem_span_boundaryEquation C hC hRO₂ hloc₂ hO₂DVR.1
    (spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn p F D hRX hO₂ hRO₂ ((hb.spec_iff).1 hO₂R).1)
  have hab : a ≠ b := by
    intro h
    subst h
    exact hne (eq_of_isLocalizationOf_of_nonUnitsIn_iff hRO hRO₂ hloc hloc₂
      fun f hf => (hka ⟨f, hf⟩).trans (hkb ⟨f, hf⟩).symm).symm
  have hli := linearIndependent_toCotangent (maximalIdealGenerators C hx) (maximalIdealGenerators_mem_maximalIdeal C hC) (span_maximalIdealGenerators C hC) C.dim
  have hsq := notMem_span_image_sup_maximalIdeal_sq (maximalIdealGenerators C hx) (maximalIdealGenerators_mem_maximalIdeal C hC) hli (S := {Sum.inl a}) (i := Sum.inl b)
    (by simp [hab.symm])
  rw [Set.image_singleton] at hsq
  have hmp := mem_span_pair_of_mem_maximalIdeal hρ hRO hdvr.1 hka hsq
  apply mem_minimalPrimes_centerIdeal_sup hb hRA hRO hRO₂ hq
  intro y hy
  have hyR : (⟨y, hy.1⟩ : R) ∈ maximalIdeal R := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hy.2 ((hb.isU_iff _).2 hu)
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 (hmp _ hyR)
  refine ⟨u, u.2, v, v.2, C.boundaryEquation a, hx a, ha, C.boundaryEquation b, hx b, hb', ?_⟩
  have := congrArg Subtype.val huv
  exact this.symm

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
