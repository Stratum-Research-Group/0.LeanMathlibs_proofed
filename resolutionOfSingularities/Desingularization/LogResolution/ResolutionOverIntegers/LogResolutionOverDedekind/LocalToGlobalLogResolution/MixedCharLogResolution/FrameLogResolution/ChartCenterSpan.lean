import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryIdealPullback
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

section
variable {k KH : Type u} [CommRing k] [Field KH] [Algebra k KH]

theorem spanIn_subset_spanIn_singleton_of_le {S T : Subalgebra k KH} (hST : S ≤ T) {X : Set KH} {w : KH} (hX : X ⊆ spanIn T {w}) :
    spanIn S X ⊆ spanIn T {w} := by
  intro z hz
  change z ∈ Submodule.span S X at hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul s x _ a =>
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 a
    refine Submodule.mem_span_singleton.2 ⟨⟨s, hST s.2⟩ * t, ?_⟩
    rw [← ht, mul_smul]
    rfl

theorem spanIn_subset_of_subset {R : Subalgebra k KH} {X : Set KH} (hX : X ⊆ R) : spanIn R X ⊆ R := by
  intro z hz
  change z ∈ Submodule.span R X at hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul s x _ a => exact mul_mem s.2 a

end

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

set_option maxHeartbeats 1000000 in
theorem exists_center_mem_spec_chartRing (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] {MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} {c : ChartDatum p K h.m}
    (hc : IsAdaptedChartDatum h MM c) (T : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (hTloc : IsLocalSubalgebra T)
    (hAT : ∀ a ∈ c.A, ∀ ha : a ∈ h.O, h.ρ ⟨a, ha⟩ ∈ T) :
    ∃ RA ∈ spec c.A, RA ≤ h.O ∧ (∀ r : h.O, (r : K) ∈ RA → h.ρ r ∈ T) ∧
      ∀ (x : h.O) (RY : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), RY ∈ h.Wa → RY ≤ h.O →
        (x : K) ∈ pullback h.F.X h.F.π RY → (∀ y : h.O, (y : K) ∈ RY → h.ρ y ∈ T) →
        h.ρ x ∈ spanIn T {h.ρ ⟨c.π₀, hc.leO hc.πA⟩} := by
  have hπO : c.π₀ ∈ h.O := hc.leO hc.πA
  have hWv : IsNormalVariety h.Wa := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p).var h.model).1
  have hIdl : IsCoherentIdeal h.Wa (pullback h.F.X h.F.π) := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p).var h.model).2.2.2.1.1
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
  have hRAT : ∀ r : h.O, (r : K) ∈ RA → h.ρ r ∈ T := by
    intro r hr
    obtain ⟨a, ha, b, hb, hbu, hrab⟩ := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p).spec_iff.1 hRA).2.2 r hr
    have hbV' : IsUnitIn V' b := ⟨hdA.1 hbu.1, hbu.2.1, hdA.1 hbu.2.2⟩
    have hbO : b ∈ h.O := hc.leO hb
    have hbV : IsUnitIn V (h.ρ ⟨b, hbO⟩) := isUnitIn_residueMap_of_isUnitIn_compositeSubalgebra (x := ⟨b, hbO⟩) hbV'
    have hbT : IsUnitIn T (h.ρ ⟨b, hbO⟩) := by
      by_contra hn
      exact (hVT.2 ⟨hAT b hb hbO, hn⟩).2 hbV
    have hrb : r * ⟨b, hbO⟩ = ⟨a, hc.leO ha⟩ := Subtype.ext (by
      change (r : K) * b = a
      rw [hrab, div_mul_cancel₀ _ hbu.2.1])
    have hρr : h.ρ r = h.ρ ⟨a, hc.leO ha⟩ * (h.ρ ⟨b, hbO⟩)⁻¹ := by
      rw [← hrb, map_mul, mul_inv_cancel_right₀ hbT.2.1]
    rw [hρr]
    exact mul_mem (hAT a ha _) hbT.2.2
  refine ⟨RA, hRA, fun z hz => hV'O z (hdA.1 hz), hRAT, ?_⟩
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
  refine Submodule.mem_span_singleton.2 ⟨⟨h.ρ ⟨r, hrO⟩, hRAT _ r.2⟩, ?_⟩
  rw [hxr, map_mul]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates
