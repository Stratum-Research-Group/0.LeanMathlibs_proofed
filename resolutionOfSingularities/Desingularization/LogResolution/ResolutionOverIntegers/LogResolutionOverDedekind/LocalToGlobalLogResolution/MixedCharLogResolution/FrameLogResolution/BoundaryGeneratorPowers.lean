import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartCenterSpan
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

theorem pullback_frame_boundaryIdeal_subset (h : ComponentSetting p K) {RY : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} :
    pullback h.F.X h.F.π RY ⊆ RY := by
  apply spanIn_subset_of_subset
  rintro f ⟨R0, hR0, hd, hf⟩
  obtain ⟨B, hB, hR0B, hBX⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p).pt h.F.var hR0
  obtain ⟨S, -, hSB, -, hS⟩ := h.F.idl B hB hBX
  rw [hS R0 hR0B] at hf
  exact hd.1 (spanIn_subset_of_subset (hSB.trans (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR0B)) hf)

set_option maxHeartbeats 1000000 in
theorem exists_pow_mem_spanIn_unitGenerator_boundaryGenerator (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] {j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH}
    {JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hy : BlowupHypotheses h j0 MM JJ) {c : ChartDatum p K h.m} (hc : IsAdaptedChartDatum h MM c)
    (T : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (hTloc : IsLocalSubalgebra T) (hR1O : c.fractionChart ≤ h.O)
    (hR1T : ∀ a ∈ c.fractionChart, ∀ ha : a ∈ h.O, h.ρ ⟨a, ha⟩ ∈ T) :
    (∃ n : ℕ, h.ρ ⟨c.g, hc.leO hc.unitGenerator_mem_chartRing⟩ ^ n ∈ spanIn T {h.ρ ⟨c.π₀, hc.leO hc.πA⟩}) ∧
      ∃ n : ℕ, h.ρ ⟨c.π₀, hc.leO hc.πA⟩ ^ n ∈ spanIn T {h.ρ ⟨c.g, hc.leO hc.unitGenerator_mem_chartRing⟩} := by
  have hπO : c.π₀ ∈ h.O := hc.leO hc.πA
  have hgO : c.g ∈ h.O := hc.leO hc.unitGenerator_mem_chartRing
  have hAT : ∀ a ∈ c.A, ∀ ha : a ∈ h.O, h.ρ ⟨a, ha⟩ ∈ T := fun a haA ha => hR1T a (c.chartRing_le_fractionChart haA) ha
  obtain ⟨RA, hRA, hRAO, hRAT, key⟩ := exists_center_mem_spec_chartRing h hc T hTloc hAT
  set Sa := residueSubalgebra h.O h.ρ RA with hSadef
  have hSaT : Sa ≤ T := fun z hz => by
    obtain ⟨y, hy', rfl⟩ := Subalgebra.mem_map.1 hz
    exact hRAT y hy'
  have hRAl := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p).spec_iff.1 hRA
  have hSaHa : Sa ∈ h.closure := ⟨c.A, hc.chart, hc.inWa, hc.leO, (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p).spec_iff.2
    ⟨Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace.isLocalSubalgebra_imagePoint h.O h.ρ hRAO hRAl.1, Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace.isLocalizationOf_imagePoint h.O h.ρ hRAO hRAl.2⟩⟩
  have hπaT : h.boundaryIdealOnClosure Sa ⊆ spanIn T {h.ρ ⟨c.π₀, hπO⟩} := by
    apply spanIn_subset_spanIn_singleton_of_le hSaT
    rintro z ⟨x, RY, hRY, hRYO, hx, hρY, rfl⟩
    exact key x RY hRY hRYO hx (fun y hy => hSaT (hρY y hy))
  have hπaSa : h.boundaryIdealOnClosure Sa ⊆ Sa := by
    apply spanIn_subset_of_subset
    rintro z ⟨x, RY, hRY, hRYO, hx, hρY, rfl⟩
    exact hρY x (pullback_frame_boundaryIdeal_subset h hx)
  refine ⟨?_, ?_⟩
  · have hgpre : c.g ∈ componentPreimage h.O h.ρ (h.blowupCenterIdeal MM) RA := by
      rw [hc.preJ RA hRA]; exact Submodule.subset_span hc.gS
    obtain ⟨_, hall⟩ := hgpre
    obtain ⟨-, n, hn⟩ := hy.cs2 Sa hSaHa (hall hRAO)
    exact ⟨n, spanIn_subset_spanIn_singleton_of_le hSaT hπaT hn⟩
  · have hπa : h.ρ ⟨c.π₀, hπO⟩ ∈ h.boundaryIdealOnClosure Sa := Submodule.subset_span ⟨⟨c.π₀, hπO⟩, RA, hc.inWa hRA, hRAO,
      by rw [hc.πgen RA hRA]; exact Submodule.mem_span_singleton_self _,
      fun y hy => Subalgebra.mem_map.2 ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨-, n, hn⟩ := hy.cs1 Sa hSaHa hπa
    refine ⟨n, spanIn_subset_spanIn_singleton_of_le hSaT ?_ hn⟩
    have hNSa : ∀ z ∈ Sa, z ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization Sa := fun z hz =>
      Algebra.subset_adjoin (isIntegral_algebraMap (R := Sa) (x := ⟨z, hz⟩))
    have hjSa : ∀ z ∈ h.blowupCenterIdeal MM Sa, z ∈ Sa := by
      intro z hz
      have hQ : ∀ n ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization Sa, n * z ∈ Sa := by
        change z ∈ Submodule.span (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization Sa) _ at hz
        induction hz using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨a, ha, c', hc', y, hy', rfl⟩ := hx
          intro n hn
          rw [show n * (a * c' * y) = c' * (n * a * y) by ring]
          exact hc'.2 _ (mul_mem (mul_mem hn (hNSa a (hπaSa ha))) hy'.1)
        | zero => intro n _; rw [mul_zero]; exact zero_mem _
        | add x y _ _ a b => intro n hn; rw [mul_add]; exact add_mem (a n hn) (b n hn)
        | smul m x _ a =>
          intro n hn
          rw [show n * (m • x) = (n * m) * x from by rw [Algebra.smul_def]; simp [mul_assoc]]
          exact a _ (mul_mem hn m.2)
      simpa using hQ 1 (one_mem _)
    have hSpre : ∀ z ∈ spanIn RA c.S, z ∈ h.O ∧ ∀ hz : z ∈ h.O, h.ρ ⟨z, hz⟩ ∈ spanIn T {h.ρ ⟨c.g, hgO⟩} := by
      intro z hz
      change z ∈ Submodule.span RA _ at hz
      induction hz using Submodule.span_induction with
      | mem s hs =>
        have hsO : s ∈ h.O := hc.leO (hc.sA hs)
        refine ⟨hsO, fun hz => ?_⟩
        have hsg : s / c.g ∈ c.fractionChart := Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)
        have hsgO : s / c.g ∈ h.O := hR1O hsg
        have heq : (⟨s, hz⟩ : h.O) = ⟨c.g, hgO⟩ * ⟨s / c.g, hsgO⟩ := Subtype.ext (by
          change s = c.g * (s / c.g)
          rw [mul_div_cancel₀ _ hc.g0])
        refine Submodule.mem_span_singleton.2 ⟨⟨h.ρ ⟨s / c.g, hsgO⟩, hR1T _ hsg hsgO⟩, ?_⟩
        rw [heq, map_mul, mul_comm]
        rfl
      | zero =>
        refine ⟨zero_mem _, fun hz => ?_⟩
        have h0 : (⟨0, hz⟩ : h.O) = 0 := rfl
        rw [h0, map_zero]
        exact Submodule.zero_mem _
      | add x y _ _ a b =>
        refine ⟨add_mem a.1 b.1, fun hz => ?_⟩
        have := add_mem (a.2 a.1) (b.2 b.1)
        rwa [← map_add] at this
      | smul r x _ a =>
        have hrO : (r : K) ∈ h.O := hRAO r.2
        refine ⟨mul_mem hrO a.1, fun hz => ?_⟩
        have hx := a.2 a.1
        have hrx : (⟨r • x, hz⟩ : h.O) = ⟨r, hrO⟩ * ⟨x, a.1⟩ := Subtype.ext rfl
        rw [hrx, map_mul]
        exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.mul_mem_span (hRAT ⟨r, hrO⟩ r.2) hx
    intro z hz
    obtain ⟨x, hxRA, rfl⟩ := Subalgebra.mem_map.1 (hjSa z hz)
    have hxpre : (x : K) ∈ componentPreimage h.O h.ρ (h.blowupCenterIdeal MM) RA := ⟨hxRA, fun _ => hz⟩
    rw [hc.preJ RA hRA] at hxpre
    exact (hSpre x hxpre).2 x.2

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates
