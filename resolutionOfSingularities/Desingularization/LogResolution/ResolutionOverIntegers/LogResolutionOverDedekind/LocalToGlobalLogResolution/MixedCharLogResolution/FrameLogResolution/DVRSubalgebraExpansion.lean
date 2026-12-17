import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TraceBoundarySnc
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem exists_eq_add_mul_of_mem_nonUnitsIn_of_isDVRSubalgebra {K KH : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    [Field KH] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {m : ℕ}
    {D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)} (hD : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D) {O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (hO : O ∈ D 0) {ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH} (hρ : IsResidueMap O ρ) {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hRX : R ∈ F.X)
    (hR1 : (1 : K) ∈ F.π R) (hRO : R ≤ O) {i : Fin m} {O₂ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hO₂ : O₂ ∈ D i.succ)
    (hne : O₂ ≠ O) (hRO₂ : R ≤ O₂) (hdvr : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (residueSubalgebra O ρ R)) :
    ∀ y ∈ nonUnitsIn R, ∃ u ∈ R, ∃ v ∈ R, ∃ s ∈ R, s ∈ nonUnitsIn O ∧ ∃ t ∈ R, t ∈ nonUnitsIn O₂ ∧ y = u * s + v * t := by
  have hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  have hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p
  obtain ⟨hOX, hODVR, hO1⟩ := (hD.1 0).2 O hO
  obtain ⟨hO₂X, hO₂DVR, -⟩ := (hD.1 i.succ).2 O₂ hO₂
  obtain ⟨A, hA, hRA, hAX⟩ := hv.pt F.var hRX
  have hAR : A ≤ R := RadiusTorsor.le_of_mem_spec hRA
  have hpt : IsChartPoint R := ⟨A, hA, hRA⟩
  have : IsLocalRing R := isLocalRing_of_isChartPoint hpt
  have : IsNoetherianRing R := isNoetherianRing_of_isChartPoint hpt
  obtain ⟨⟨C, hC⟩, -⟩ := hD.2 R hRX hR1
  have hx := boundaryEquation_mem C hC
  have hOR : O ∈ spec R := hb.mid (hv.chart_mem F.var hAX hOX (hAR.trans hRO)) hAR hRO
  have hO₂R : O₂ ∈ spec R := hb.mid (hv.chart_mem F.var hAX hO₂X (hAR.trans hRO₂)) hAR hRO₂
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
