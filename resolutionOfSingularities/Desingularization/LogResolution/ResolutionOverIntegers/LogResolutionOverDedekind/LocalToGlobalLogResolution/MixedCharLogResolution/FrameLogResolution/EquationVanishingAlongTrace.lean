import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.EquationTraceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TraceDivisors
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

theorem equationVanishesAlongOwnTrace (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : EquationVanishesAlongOwnTrace.{u} p := by
  intro K _ _ _ h _ j0 MM JJ hy hdis c hc T hT hZ hR1O hLoc _ gT πT fT hg hπ hf hpull hπ0 hf0 i S hS hTS
  have hb := chartAxioms_of_isNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)
  obtain ⟨R', hR'X, h1R', hR'O, ⟨O', hO'D, hne, hR'O'⟩, rfl, hdvr⟩ := hS
  have hAT : ∀ a ∈ c.A, ∀ ha : a ∈ h.O, h.ρ ⟨a, ha⟩ ∈ T := fun a haA ha =>
    hLoc.1 (Subalgebra.mem_map.2 ⟨⟨a, ha⟩, c.chartRing_le_fractionChart haA, rfl⟩)
  have hV : IsValuationSubalgebra (compositeValuationRing h.O h.ρ (residueSubalgebra h.O h.ρ R')) := isValuationSubalgebra_compositeValuationRing (mem_component_or_inv_mem h) h.res hdvr.1
  have hR'W := mem_modelSpace_of_one_mem_boundaryIdeal h hR'X h1R'
  have hd' := dominates_compositeValuationRing h.res hR'O (isLocalSubalgebra_of_mem (isNormalVariety_modelSpace h) hR'W)
  have hAV : c.A ≤ compositeValuationRing h.O h.ρ (residueSubalgebra h.O h.ρ R') := fun a ha => ⟨hc.leO ha, hTS (hAT a ha (hc.leO ha))⟩
  obtain ⟨cc, ⟨hcc, hdc⟩, -⟩ := hb.centre (hb.val hV).1 hAV
  have hccR' : cc = R' := (isNormalVariety_modelSpace h).2 cc (hc.inWa hcc) R' hR'W _ hV hdc hd'
  subst hccR'
  have hfsI : c.fs i ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D i.succ \ {h.O}) cc := by
    rw [hc.divs i cc hcc]
    exact Submodule.subset_span rfl
  have hfsO' : c.fs i ∈ nonUnitsIn O' := hfsI.2 O' ⟨hO'D, hne⟩ hR'O'
  have hfsR : c.fs i ∈ nonUnitsIn cc := ⟨hfsI.1, fun hu => hfsO'.2 ⟨hR'O' hu.1, hu.2.1, hR'O' hu.2.2⟩⟩
  obtain ⟨hxO, hx⟩ := exists_residueMap_mem_nonUnitsIn h.res (hd'.2 hfsR)
  rw [hf i]
  exact hx

theorem existsLabelledSncCoordinates_of_zeroLocus_notVanishing_orderOne (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hV : ZeroLocusEquationSubsetBoundaryUnionTrace.{u} p) (hOff : EquationNotVanishingAlongOtherTraces.{u} p) (hOrd : EquationOrderOneAlongOwnTrace.{u} p) :
    ExistsLabelledSncCoordinates.{u} p :=
  existsLabelledSncCoordinates_of_equation_trace_conditions p hV (equationVanishesAlongOwnTrace p) hOff hOrd

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
