import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BlowupPointLiesOverBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

set_option maxHeartbeats 1000000 in
theorem pullback_boundaryIdeal_eq_spanIn_boundaryGenerator (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] {j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} {c : ChartDatum p K h.m}
    (hc : IsAdaptedChartDatum h MM c) (T : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (hT : T ∈ normalizedBlowup h.FH.X j0)
    (hAT : ∀ a ∈ c.A, ∀ ha : a ∈ h.O, h.ρ ⟨a, ha⟩ ∈ T) :
    pullback h.FH.X h.FH.π T = spanIn T {h.ρ ⟨c.π₀, hc.leO hc.πA⟩} := by
  have hπO : c.π₀ ∈ h.O := hc.leO hc.πA
  have hWv : IsNormalVariety h.Wa := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p).var h.model).1
  have hIdl : IsCoherentIdeal h.Wa (pullback h.F.X h.F.π) := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p).var h.model).2.2.2.1.1
  obtain ⟨S0, hS0, -, -, -, chart, -, hTA0, hdS0⟩ := hT
  have hTloc : IsLocalSubalgebra T := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p).spec_iff.1 hTA0).1
  obtain ⟨V, hV, hVT⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.exists_isValuationSubalgebra_dominates (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) hTloc
  set V' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebraImage.compositeSubalgebra h.O h.ρ V with hV'
  have hV'loc : IsLocalSubalgebra V' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebraImage.isLocalSubalgebra_compositeSubalgebra h.O h.ρ h.res.2 hV
  have hmemV' : ∀ (y : h.O), h.ρ y ∈ V → (y : K) ∈ V' := fun y hyV =>
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebraImage.mem_compositeSubalgebra h.O h.ρ).2 ⟨y, hyV, rfl⟩
  have hV'O : ∀ z ∈ V', z ∈ h.O := fun z hz => by
    obtain ⟨y, -, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebraImage.mem_compositeSubalgebra h.O h.ρ).1 hz
    exact y.2
  have hAV' : c.A ≤ V' := fun a ha => hmemV' ⟨a, hc.leO ha⟩ (hVT.1 (hAT a ha _))
  obtain ⟨RA, ⟨hRA, hdA⟩, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p).centre hV'loc hAV'
  have himg : ∀ (B : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH), RA ∈ spec B →
      (∀ b ∈ B, ∀ hb : b ∈ h.O, h.ρ ⟨b, hb⟩ ∈ S) → nonUnitsIn S ⊆ nonUnitsIn V →
      ∀ r : h.O, (r : K) ∈ RA → h.ρ r ∈ S := by
    intro B S hRB hBS hSV r hr
    obtain ⟨a, ha, b, hb, hbu, hrab⟩ := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p).spec_iff.1 hRB).2.2 r hr
    have hbV' : IsUnitIn V' b := ⟨hdA.1 hbu.1, hbu.2.1, hdA.1 hbu.2.2⟩
    have hbO : b ∈ h.O := hV'O b hbV'.1
    have haO : a ∈ h.O := hV'O a (hdA.1 ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRB) ha))
    have hbV : IsUnitIn V (h.ρ ⟨b, hbO⟩) := isUnitIn_residueMap_of_isUnitIn_compositeSubalgebra (x := ⟨b, hbO⟩) hbV'
    have hbS : IsUnitIn S (h.ρ ⟨b, hbO⟩) := by
      by_contra hn
      exact (hSV ⟨hBS b hb hbO, hn⟩).2 hbV
    have hrb : r * ⟨b, hbO⟩ = ⟨a, haO⟩ := Subtype.ext (by
      change (r : K) * b = a
      rw [hrab, div_mul_cancel₀ _ hbu.2.1])
    have hρr : h.ρ r = h.ρ ⟨a, haO⟩ * (h.ρ ⟨b, hbO⟩)⁻¹ := by
      rw [← hrb, map_mul, mul_inv_cancel_right₀ hbS.2.1]
    rw [hρr]
    exact mul_mem (hBS a ha haO) hbS.2.2
  apply le_antisymm
  · have key : ∀ (x : h.O) (RY : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), RY ∈ h.Wa → RY ≤ h.O →
        (x : K) ∈ pullback h.F.X h.F.π RY → (∀ y : h.O, (y : K) ∈ RY → h.ρ y ∈ T) →
        h.ρ x ∈ spanIn T {h.ρ ⟨c.π₀, hπO⟩} := by
      intro x RY hRY hRYO hx hρY
      have hYV : RY ≤ V' := fun y hy => hmemV' ⟨y, hRYO hy⟩ (hVT.1 (hρY ⟨y, hRYO hy⟩ hy))
      obtain ⟨B, -, hRYB, hBW⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p).pt hWv hRY
      have hBV : B ≤ V' := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRYB).trans hYV
      obtain ⟨RB, ⟨hRB, hdB⟩, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p).centre hV'loc hBV
      have hEq : RB = RA := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p).dom_eq hWv (hBW hRB) (hc.inWa hRA) hV'loc hdB hdA
      have hle : RY ≤ RB :=
        le_of_isLocalizationOf_of_dominates ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p).spec_iff.1 hRYB).2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRB) hdB hYV
      have hxA : (x : K) ∈ pullback h.F.X h.F.π RA := hEq ▸ coherentIdeal_subset_of_le hWv hIdl hRY (hBW hRB) hle hx
      rw [hc.πgen RA hRA] at hxA
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hxA
      have hrO : (r : K) ∈ h.O := hV'O r (hdA.1 r.2)
      have hxr : x = ⟨r, hrO⟩ * ⟨c.π₀, hπO⟩ := Subtype.ext (by
        change (x : K) = r * c.π₀
        rw [← hr]; rfl)
      refine Submodule.mem_span_singleton.2 ⟨⟨h.ρ ⟨r, hrO⟩, himg c.A T hRA hAT hVT.2 _ r.2⟩, ?_⟩
      rw [hxr, map_mul]
      rfl
    intro z hz
    unfold pullback spanIn at hz
    refine (Submodule.span_le.2 ?_) hz
    rintro f ⟨S, hS, hdS, hf⟩
    rw [h.hfr.2.1 S hS] at hf
    unfold pullbackAlong spanIn at hf
    change f ∈ Submodule.span S _ at hf
    induction hf using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, RY, hRY, hRYO, hx, hρY, rfl⟩ := hz
      exact key x RY hRY hRYO hx fun y hy => hdS.1 (hρY y hy)
    | zero => exact zero_mem _
    | add x y _ _ a b => exact add_mem a b
    | smul s x _ a => exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.mul_mem_span (hdS.1 s.2) a
  · have hmem : h.ρ ⟨c.π₀, hπO⟩ ∈ h.FH.π S0 := by
      rw [h.hfr.2.1 S0 hS0]
      obtain ⟨A', hA', hA'W, hA'O, hS0N⟩ := (h.hfr.1 ▸ hS0 : S0 ∈ normalizedClosure h.Wa h.O h.ρ)
      have hA'S : ∀ b ∈ A', ∀ hb : b ∈ h.O, h.ρ ⟨b, hb⟩ ∈ S0 := fun b hb hbO => by
        have hm : h.ρ ⟨b, hbO⟩ ∈ (A'.comap h.O.val).map h.ρ := Subalgebra.mem_map.2 ⟨⟨b, hbO⟩, hb, rfl⟩
        exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.le_of_mem_spec hS0N (Algebra.subset_adjoin
          (isIntegral_algebraMap (R := (A'.comap h.O.val).map h.ρ) (x := ⟨_, hm⟩)))
      have hA'V' : A' ≤ V' := fun b hb => hmemV' ⟨b, hA'O hb⟩ (hVT.1 (hdS0.1 (hA'S b hb _)))
      obtain ⟨R', ⟨hR', hdR'⟩, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p).centre hV'loc hA'V'
      have hEq : R' = RA := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p).dom_eq hWv (hA'W hR') (hc.inWa hRA) hV'loc hdR' hdA
      have hSV : nonUnitsIn S0 ⊆ nonUnitsIn V := hdS0.2.trans hVT.2
      refine Submodule.subset_span ⟨⟨c.π₀, hπO⟩, RA, hc.inWa hRA, fun z hz => hV'O z (hdA.1 hz), ?_,
        fun y hy => himg A' S0 (hEq ▸ hR') hA'S hSV y hy, rfl⟩
      rw [hc.πgen RA hRA]
      exact Submodule.mem_span_singleton_self _
    have h1 : h.ρ ⟨c.π₀, hπO⟩ ∈ pullback h.FH.X h.FH.π T :=
      Submodule.subset_span ⟨S0, hS0, hdS0, hmem⟩
    intro z hz
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact Submodule.smul_mem _ t h1

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates
