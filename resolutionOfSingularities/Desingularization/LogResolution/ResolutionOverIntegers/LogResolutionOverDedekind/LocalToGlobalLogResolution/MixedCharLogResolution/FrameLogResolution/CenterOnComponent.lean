import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LocalSeminormOfResidueDvr
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentConductor
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelTube
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueDvrSeminorm

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

theorem exists_point_centered_on_component (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : ExistsPointCentredOnComponent.{u} p := by
  intro K _ _ _ F flat hOK m D hD W hW R hRW hZ i O hO hRO
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hV := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  have hPt := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.valuativePointProperties.{u} p
  obtain ⟨vW, -, mdW, qW, -, offZ⟩ := hM.var hW
  obtain ⟨hOX, -, hO1⟩ := (hD.1 i).2 O hO
  have hOW : O ∈ W := ((offZ O).2 ⟨hOX, hO1⟩).1
  have hO1W : (1 : K) ∈ pullback F.X F.π O := ((offZ O).2 ⟨hOX, hO1⟩).2
  obtain ⟨A, hAc, hRA, hAW⟩ := hV.pt vW hRW
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  have hOA : O ∈ spec A := hV.chart_mem vW hAW hOW (hAR.trans hRO)
  have hLocO : IsLocalSubalgebra O := (hB.spec_iff.1 hOA).1
  have hfrac : ∀ x ∈ O, ∃ a ∈ R, ∃ b ∈ R, IsUnitIn O b ∧ x = a / b := fun x hx => by
    obtain ⟨a, ha, b, hb, hu, e⟩ := (hB.spec_iff.1 hOA).2.2 x hx
    exact ⟨a, hAR ha, b, hAR hb, hu, e⟩
  obtain ⟨S, Sfin, SA, -, hSgen⟩ := qW.1 A hAc hAW
  have hSRsub : S ⊆ R := fun g hg => hAR (SA hg)
  have hSR : ∀ g ∈ S, ¬ IsUnitIn R g := fun g hg hu => hZ (by
    have hgR : g ∈ pullback F.X F.π R := by rw [hSgen R hRA]; exact Submodule.subset_span hg
    exact ModelProperties.one_mem_of_isUnitIn (ModelProperties.spanIn_eq_self (ModelProperties.isOpenSubspace_self vW) qW.1 hRW) hgR hu)
  have hSO : ∃ s ∈ S, IsUnitIn O s := by
    by_contra hn
    push Not at hn
    have h1 : (1 : K) ∈ spanIn O S := by rw [← hSgen O hOA]; exact hO1W
    have hsub : S ⊆ nonUnitsIn O := fun g hg => ⟨hRO (hSRsub hg), hn g hg⟩
    have : (1 : K) ∈ nonUnitsIn O := by
      rw [← hB.nonU_add hLocO]; exact Submodule.span_mono hsub h1
    exact this.2 ⟨O.one_mem, one_ne_zero, by rw [inv_one]; exact O.one_mem⟩
  obtain ⟨s, hsS, hsO⟩ := hSO
  have : IsLocalRing O.toSubring := hB.loc_iff.1 hLocO
  obtain ⟨w, hwR, hc, hpos⟩ :=
    exists_localSeminorm_isCentredAt_pos hRO (PrincipalIdealNorm.isChartPoint_of_mem hV vW hRW) hfrac (hSRsub hsS) (hSR s hsS) hsO
  obtain ⟨R0, h0, d⟩ := mdW.1 R hRW
  have c0 := isCentredAt_of_dominates hc d
  obtain ⟨⟨g, hgS, hg⟩, hle⟩ :=
    hPt.norm (J := pullback F.X F.π) vW hRW hc Sfin ⟨s, hsS⟩ hSRsub (hSgen R hRA)
  have pos : 0 < idealNorm W (pullback F.X F.π) w :=
    lt_of_lt_of_le hpos (hle s (by rw [hSgen R hRA]; exact Submodule.subset_span hsS))
  have lt1 : idealNorm W (pullback F.X F.π) w < 1 := by
    rw [hg]; exact (hc.2 g (hSRsub hgS)).2.2 (hSR g hgS)
  have ln := Real.log_neg pos lt1
  obtain ⟨w', ⟨pw1, -⟩, pc, pn⟩ := hPt.pow w (-1 / Real.log (idealNorm W (pullback F.X F.π) w))
    (div_pos_of_neg_of_neg (by norm_num) ln)
  have pn' := pn W (pullback F.X F.π) vW qW.1
  rw [Real.rpow_def_of_pos pos, mul_div_assoc', mul_neg_one, neg_div, div_self ln.ne] at pn'
  have hnp : idealNorm W (pullback F.X F.π) w' = idealNorm F.X F.π w' :=
    hPt.norm_pull F.var vW mdW.1 F.idl ⟨R, hRW, (pc R).2 hc⟩
  refine ⟨w', ⟨⟨by rw [pw1, hwR]; exact hOX, by rw [pw1, hwR]; exact hO1, R0, h0, (pc R0).2 c0⟩,
    hnp.symm.trans pn'⟩, (pc R).2 hc, pw1.trans hwR⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
