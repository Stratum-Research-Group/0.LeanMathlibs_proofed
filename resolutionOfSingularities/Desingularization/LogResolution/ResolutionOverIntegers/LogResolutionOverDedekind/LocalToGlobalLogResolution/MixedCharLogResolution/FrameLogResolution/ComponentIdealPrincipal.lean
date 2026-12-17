import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrincipalComponentIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.SpanInPrimeDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

theorem componentIdealPrincipal (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : ComponentIdealPrincipal.{u} p := by
  intro K _ _ _ h _ j0 MM JJ H R hRW hRZ i O' hO' hRO'
  have : IsNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.isNoetherianRing p
  have hV := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hmv := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p).var h.model
  have hvar : IsNormalVariety h.Wa := hmv.1
  have hpt : IsChartPoint R := NormalizedBlowupCalculus.isChartPoint_of_mem hV hvar hRW
  have hreg : IsRegularLocalRing R :=
    Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.isRegularLocalRingOfSnc p K _ R hpt (H.snc R hRW hRZ).1
  obtain ⟨hO'X, hdvr, hO'1⟩ := (h.dd.1 i).2 O' hO'
  have hO'W : O' ∈ h.Wa := ((hmv.2.2.2.2.2 O').2 ⟨hO'X, hO'1⟩).1
  have : IsNoetherianRing O' := hdvr.2.1
  obtain ⟨x, -, -, -, hx⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.PrimeBoundaryDivisors.exists_spanIn_eq_inter_nonUnitsIn hvar hRW hO'W hdvr.1 hdvr.2.2 hRO'
  refine ⟨x, ?_⟩
  ext z
  constructor
  · rintro ⟨hzR, hz⟩
    exact (hx z).1 ⟨hzR, hz O' (Set.mem_singleton _) hRO'⟩
  · intro hz
    obtain ⟨hzR, hzN⟩ := (hx z).2 hz
    exact ⟨hzR, fun O'' hO'' _ => Set.mem_singleton_iff.1 hO'' ▸ hzN⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover
