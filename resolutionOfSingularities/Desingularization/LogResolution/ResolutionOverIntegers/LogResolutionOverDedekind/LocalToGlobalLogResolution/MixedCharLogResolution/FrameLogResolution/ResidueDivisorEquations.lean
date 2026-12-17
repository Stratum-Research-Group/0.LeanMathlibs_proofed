import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartDatum
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CompositeSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisibilityBound

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses IsLocalRing

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

set_option maxHeartbeats 1000000 in
theorem exists_residueMap_divisorEquations_eq_mul (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] {MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH}
    {c c' : ChartDatum p K h.m} (hc : IsAdaptedChartDatum h MM c) (hc' : IsAdaptedChartDatum h MM c') (ξ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH)
    (hξ : IsLocalSubalgebra ξ) (hAξ : ∀ a ∈ c.A, ∀ ha : a ∈ h.O, h.ρ ⟨a, ha⟩ ∈ ξ)
    (hA'ξ : ∀ a ∈ c'.A, ∀ ha : a ∈ h.O, h.ρ ⟨a, ha⟩ ∈ ξ) (i : Fin h.m) :
    ∃ r ∈ ξ, h.ρ ⟨c'.fs i, hc'.leO (hc'.fsA i)⟩ = r * h.ρ ⟨c.fs i, hc.leO (hc.fsA i)⟩ := by
  have hWv : IsNormalVariety h.Wa := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p).var h.model).1
  set V' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebra.compositeSubalgebra h.O h.ρ ξ with hV'
  have hV'loc : IsLocalSubalgebra V' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebra.isLocalSubalgebra_compositeSubalgebra h.res.2 hξ
  have hmemV' : ∀ (y : h.O), h.ρ y ∈ ξ → (y : K) ∈ V' := fun y hyV =>
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebra.mem_compositeSubalgebra.2 ⟨y, hyV, rfl⟩
  have hV'O : ∀ z ∈ V', z ∈ h.O := fun z hz => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebra.compositeSubalgebra_le _ _ _ hz
  have hAV' : c.A ≤ V' := fun a ha => hmemV' ⟨a, hc.leO ha⟩ (hAξ a ha _)
  have hA'V' : c'.A ≤ V' := fun a ha => hmemV' ⟨a, hc'.leO ha⟩ (hA'ξ a ha _)
  obtain ⟨RA, ⟨hRA, hdA⟩, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p).centre hV'loc hAV'
  obtain ⟨RA', ⟨hRA', hdA'⟩, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p).centre hV'loc hA'V'
  have hEq : RA' = RA :=
    (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p).dom_eq hWv (hc'.inWa hRA') (hc.inWa hRA) hV'loc hdA' hdA
  have himg : ∀ r : h.O, (r : K) ∈ RA → h.ρ r ∈ ξ := by
    intro r hr
    obtain ⟨a, ha, b, hb, hbu, hrab⟩ := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p).spec_iff.1 hRA).2.2 r hr
    have hbV' : IsUnitIn V' b := ⟨hdA.1 hbu.1, hbu.2.1, hdA.1 hbu.2.2⟩
    have hbO : b ∈ h.O := hV'O b hbV'.1
    have haO : a ∈ h.O := hV'O a (hdA.1 ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRA) ha))
    have hbS : IsUnitIn ξ (h.ρ ⟨b, hbO⟩) :=
      (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebra.isUnitIn_compositeSubalgebra_iff h.res.2 (y := ⟨b, hbO⟩) (hAξ b hb hbO)).1 hbV'
    have hrb : r * ⟨b, hbO⟩ = ⟨a, haO⟩ := Subtype.ext (by
      change (r : K) * b = a
      rw [hrab, div_mul_cancel₀ _ hbu.2.1])
    have hρr : h.ρ r = h.ρ ⟨a, haO⟩ * (h.ρ ⟨b, hbO⟩)⁻¹ := by
      rw [← hrb, map_mul, mul_inv_cancel_right₀ hbS.2.1]
    rw [hρr]
    exact mul_mem (hAξ a ha haO) hbS.2.2
  have h1 : c'.fs i ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D i.succ \ {h.O}) RA' := by
    rw [hc'.divs i RA' hRA']
    exact Submodule.mem_span_singleton_self _
  rw [hEq, hc.divs i RA hRA] at h1
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
  have hrO : (r : K) ∈ h.O := hV'O r (hdA.1 r.2)
  have hxr : (⟨c'.fs i, hc'.leO (hc'.fsA i)⟩ : h.O) = ⟨r, hrO⟩ * ⟨c.fs i, hc.leO (hc.fsA i)⟩ :=
    Subtype.ext (by
      change c'.fs i = r * c.fs i
      rw [← hr]; rfl)
  exact ⟨h.ρ ⟨r, hrO⟩, himg _ r.2, by rw [hxr, map_mul]⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisibilityBound
