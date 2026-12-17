import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SncComponentOtherMonomialsUnits
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.KrullDomain
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorChartStructure Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionBlowup
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem existsDvrLocalizationWithNonUnit : ExistsDvrLocalizationWithNonUnit.{u} p := by
  intro K _ _ _ B R' hB hR' x hx hx0
  have : IsNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.isNoetherianRing p
  have hpt : IsChartPoint R' := ⟨B, hB, hR'⟩
  obtain ⟨ξ, hξ, hD, hu⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion.exists_dvr_mem_spec_not_isUnitIn hpt hx hx0
  obtain ⟨P, hP, rfl⟩ := hξ
  haveI := hP
  have hR'ξ : R' ≤ localizationAt R' P := le_of_mem_spec ⟨P, hP, rfl⟩
  have hptξ : IsChartPoint (localizationAt R' P) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion.isChartPoint_localizationAt hpt P
  obtain ⟨-, -, hFr, hN, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isChartPoint hptξ
  have hval := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion.isValuationSubalgebra_of_isDiscreteValuationRing hFr hD
  refine ⟨localizationAt R' P, ⟨hval, hN, x⁻¹, fun hxi => hu ⟨hR'ξ hx.1, hx0, hxi⟩⟩, hR'ξ, ⟨hR'ξ hx.1, hu⟩, ?_⟩
  intro y hy
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hP).1 hy
  exact ⟨a, a.2, b, b.2, (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hP b).2 hb, rfl⟩

theorem unitPointsOfLargerMonoidChartMemSpec_of_snc (hS : SncComponentOtherMonomialsUnits.{u} p) : UnitPointsOfLargerMonoidChartMemSpec.{u} p :=
  unitPointsOfLargerMonoidChartMemSpec_of_dvr_of_snc p (existsDvrLocalizationWithNonUnit p) hS

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
