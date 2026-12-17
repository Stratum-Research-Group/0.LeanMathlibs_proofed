import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LabelledSncCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentResidueChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NonUnitsInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem residueMap_ne_zero_of_one_mem_spanIn (h : ComponentSetting p K) {a : K} (ha : a ∈ h.O) (h1 : (1 : K) ∈ spanIn h.O {a}) :
    h.ρ ⟨a, ha⟩ ≠ 0 := by
  intro h0
  apply (h.res.2 _).1 h0
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h1
  have ht' : (t : K) * a = 1 := ht
  have ha0 : a ≠ 0 := right_ne_zero_of_mul_eq_one ht'
  refine ⟨ha, ha0, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left ht']
  exact t.2

theorem residueMap_chartDatum_ne_zero (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] {MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH}
    {c : ChartDatum p K h.m} (hc : IsAdaptedChartDatum h MM c) :
    h.ρ ⟨c.π₀, hc.leO hc.πA⟩ ≠ 0 ∧ ∀ i, h.ρ ⟨c.fs i, hc.leO (hc.fsA i)⟩ ≠ 0 := by
  have hWv : IsNormalVariety h.Wa := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p).var h.model).1
  have hOW : h.O ∈ h.Wa := ConductorOfNormalization.component_mem_modelSpace h
  have hOA : h.O ∈ spec c.A := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p).chart_mem hWv hc.inWa hOW hc.leO
  have hd := (h.dd.1 0).2 h.O h.hO
  refine ⟨residueMap_ne_zero_of_one_mem_spanIn h _ ?_, fun i => residueMap_ne_zero_of_one_mem_spanIn h _ ?_⟩
  · rw [← hc.πgen h.O hOA]
    exact ((((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p).var h.model).2.2.2.2.2 h.O).2 ⟨hd.1, hd.2.2⟩).2
  · rw [← hc.divs i h.O hOA]
    refine ⟨one_mem _, fun O' hO' hle => ?_⟩
    exfalso
    have hd' := (h.dd.1 i.succ).2 O' hO'.1
    exact hO'.2 (SplitToricChart.eq_of_le_of_isDVRSubalgebra hd.2.1 hd'.2.1 hle).symm

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DisjointedDivisors Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates

theorem existsBoundaryCoordinateDatum_of_existsLabelledSncCoordinates (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (H : ExistsLabelledSncCoordinates.{u} p) : ExistsBoundaryCoordinateDatum.{u} p := by
  intro K _ _ _ h _ j0 MM JJ hy hdis c hc T hT hZ hR1O hLoc _ gT πT fT hg hπ hf hpull
  obtain ⟨hπ0, hf0⟩ := residueMap_chartDatum_ne_zero h hc
  obtain ⟨r, e, τ, hS⟩ := H K h j0 MM JJ hy hdis c hc T hT hZ hR1O hLoc gT πT fT hg hπ hf hpull
    (fun h0 => hπ0 (by rw [← hπ, h0]; rfl)) (fun i h0 => hf0 i (by rw [← hf i, h0]; rfl))
  exact exists_isBoundaryCoordinateDatum_of_isLabelledSncCoordinates T πT fT e τ hS

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
