import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrincipalComponentIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.HomogeneousRankZero
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Submodule

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

theorem residueSubalgebra_mem_closure (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (h : ComponentSetting.{u} p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hV : IsOpenSubspace V h.Wa)
    {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ V) (hRO : R ≤ h.O) : residueSubalgebra h.O h.ρ R ∈ h.closure := by
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p
  obtain ⟨A, hA, hRA, hAV⟩ := hV.2 R hR
  obtain ⟨hRl, hAR, hfr⟩ := hB.spec_iff.1 hRA
  refine ⟨A, hA, hAV.trans hV.1, hAR.trans hRO, ?_⟩
  rw [(Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p).spec_iff]
  refine ⟨AdmissibleIdealPullback.isLocalSubalgebra_imagePoint h.ρ hRO hRl, fun z ⟨x, hxA, e⟩ => ⟨x, hAR hxA, e⟩, ?_⟩
  rintro _ ⟨x, hxR, rfl⟩
  obtain ⟨a, ha, b, hb, hbU, hx⟩ := hfr (x : K) hxR
  obtain ⟨hbR, hb0, hbi⟩ := hbU
  have hbiO : (b : K)⁻¹ ∈ h.O := hRO hbi
  let a' : h.O := ⟨a, hAR.trans hRO ha⟩
  let b' : h.O := ⟨b, hAR.trans hRO hb⟩
  have hmul : h.ρ b' * h.ρ ⟨_, hbiO⟩ = 1 := by
    rw [← map_mul, ← map_one h.ρ]; congr 1; apply Subtype.ext; simp [b', hb0]
  have hρb0 : h.ρ b' ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  refine ⟨h.ρ a', ⟨a', ha, rfl⟩, h.ρ b', ⟨b', hb, rfl⟩, ⟨⟨b', hbR, rfl⟩, hρb0, ?_⟩, ?_⟩
  · rw [inv_eq_of_mul_eq_one_right hmul]; exact ⟨⟨_, hbiO⟩, hbi, rfl⟩
  · have e : x * b' = a' := Subtype.ext (by
      show (x : K) * b = a
      rw [hx]; field_simp)
    have e2 := congrArg h.ρ e
    rw [map_mul] at e2
    exact eq_div_of_mul_eq hρb0 e2

theorem exists_isUnitIn_component_mem_pullback (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (h : ComponentSetting.{u} p K) {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hRW : R ∈ h.Wa) (hRO : R ≤ h.O) :
    ∃ x ∈ pullback h.F.X h.F.π R, x ∈ R ∧ IsUnitIn h.O x := by
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p
  have hV := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hmv := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p).var h.model
  have hvar : IsNormalVariety h.Wa := hmv.1
  obtain ⟨hOX, hdvr, hO1⟩ := (h.dd.1 0).2 h.O h.hO
  obtain ⟨hOW, hO1'⟩ := (hmv.2.2.2.2.2 h.O).2 ⟨hOX, hO1⟩
  have hOl : IsLocalSubalgebra h.O := (hB.val hdvr.1).1
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hvar hRW
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  have hOA : h.O ∈ spec A := hV.chart_mem hvar hAW hOW (hAR.trans hRO)
  obtain ⟨S, -, hSA, -, hS⟩ := hmv.2.2.2.1.1 A hA hAW
  by_contra hcon
  have hall : S ⊆ nonUnitsIn h.O := fun s hs =>
    ⟨hAR.trans hRO (hSA hs), fun hU => hcon ⟨s, by rw [hS R hRA]; exact NormalizedBlowupProperties.subset_spanIn _ _ hs, hAR (hSA hs), hU⟩⟩
  have h1 : (1 : K) ∈ nonUnitsIn h.O := by
    rw [← hB.nonU_add hOl]
    rw [hS h.O hOA] at hO1'
    exact Submodule.span_mono hall hO1'
  exact h1.2 ⟨h.O.one_mem, one_ne_zero, by rw [inv_one]; exact h.O.one_mem⟩

theorem existsUnitInIdealAt (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : ExistsUnitInIdealAt.{u} p := by
  intro K _ _ _ h _ j0 MM JJ H R hRW hRO hRZ hoff
  have hV := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hvar : IsNormalVariety h.Wa := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p).var h.model).1
  have hS : residueSubalgebra h.O h.ρ R ∈ h.closure :=
    residueSubalgebra_mem_closure p h (NormalizedBlowupCalculus.isOpenSubspace_self hV hvar) hRW hRO
  obtain ⟨x, hxπR, hxR, hxU⟩ := exists_isUnitIn_component_mem_pullback p h hRW hRO
  have hxO : x ∈ h.O := hxU.1
  have hxπ : h.ρ ⟨x, hxO⟩ ∈ h.boundaryIdealOnClosure (residueSubalgebra h.O h.ρ R) := by
    refine Submodule.subset_span ⟨⟨x, hxO⟩, R, hRW, hRO, hxπR, fun y hy => ?_, rfl⟩
    exact ⟨y, hy, rfl⟩
  obtain ⟨-, n, hn⟩ := H.cs1 _ hS hxπ
  have hj : h.ρ ⟨x, hxO⟩ ^ n ∈ h.blowupCenterIdeal MM (residueSubalgebra h.O h.ρ R) := by
    have h1 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizedBlowupProperties.spanIn_mono (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_normalization (residueSubalgebra h.O h.ρ R)) hn
    have h2 : spanIn (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra h.O h.ρ R)) (h.blowupCenterIdeal MM (residueSubalgebra h.O h.ρ R)) = h.blowupCenterIdeal MM (residueSubalgebra h.O h.ρ R) := by
      show spanIn _ (spanIn _ _) = spanIn _ _
      unfold spanIn; rw [span_eq]
    rw [h2] at h1; exact h1
  have hxn : x ^ n ∈ JJ R := by
    rw [H.jj R hRW hoff]
    refine ⟨pow_mem hxR n, fun hle => ?_⟩
    have e : (⟨x ^ n, hle (pow_mem hxR n)⟩ : h.O) = (⟨x, hxO⟩ : h.O) ^ n :=
      Subtype.ext (by simp)
    rw [e, map_pow]
    exact hj
  exact ⟨_, hxn, pow_mem hxU.1 n, pow_ne_zero n hxU.2.1, by rw [← inv_pow]; exact pow_mem hxU.2.2 n⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover
