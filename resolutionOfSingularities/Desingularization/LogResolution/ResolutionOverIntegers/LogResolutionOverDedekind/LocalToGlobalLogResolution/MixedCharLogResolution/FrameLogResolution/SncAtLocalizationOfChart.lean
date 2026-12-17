import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CoherentChartDivisorIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

theorem divisorComponentsAtChartPrime (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : DivisorComponentsAtChartPrime.{u} p := by
  intro K _ _ _ h _ j0 MM JJ hy c hc e P hP hu hπ hW hO hZ r s x y σ γ α b hy1 hα1 hreg hrsp hg hπ' hf
  refine ⟨?_, ?_, ?_⟩
  · exact nonUnitsIn_component_inter_localizationAt_eq_spanIn h MM c hc e P hO r s x y σ b hreg hrsp hf
  · exact exists_nonUnitsIn_inter_eq_spanIn_of_mem_divisors h MM c hc e P r s x y σ γ α b hy1 hreg hrsp hg hπ' hf hα1
  · exact exists_divisor_nonUnitsIn_inter_eq_spanIn h j0 MM JJ hy c hc e P hW hO r s x y σ γ α b hy1 hreg hrsp hg hπ' hf hα1

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

theorem sncAtLocalizationOfChart (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : SncAtLocalizationOfChart.{u} p :=
  SncAtChartLocalization.sncAtLocalizationOfChart_of_divisorComponentsAtChartPrime p (SncAtChartLocalization.divisorComponentsAtChartPrime p)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
