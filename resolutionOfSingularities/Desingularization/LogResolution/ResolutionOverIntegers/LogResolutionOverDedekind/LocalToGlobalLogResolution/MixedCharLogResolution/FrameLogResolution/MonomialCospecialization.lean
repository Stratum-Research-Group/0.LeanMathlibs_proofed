import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartPrimeMonomialsCutBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DualMonomials Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LogStratifiedSpace

theorem monomialsCospecialize_of_hasDualMonomials (hU : HasDualMonomialsOffCenter.{u} p) (hZ : HasDualMonomialsOverCenter.{u} p) : MonomialsCospecialize.{u} p := by
  intro K _ _ _ F nD D V h R hR R' hR' hle m' hm'
  by_cases h1' : (1 : K) ∈ pullback F.X F.π R'
  · by_cases h1 : (1 : K) ∈ pullback F.X F.π R
    · exact exists_isUnitIn_div_of_isGoodChartSpace h hR hR' hle (hU K F D V h R hR R' hR' hle h1) hm'
    · exact exists_isUnitIn_div_of_isGoodChartSpace h hR hR' hle (hZ K F D V h R hR R' hR' hle h1 h1') hm'
  · exact exists_isUnitIn_div_of_one_not_mem_pullback h hR hR' hle h1' hm'

theorem monomialsCospecialize_of_chartPrimeMonomialsCutBoundary (hP : ChartPrimeMonomialsCutBoundary (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) : MonomialsCospecialize.{u} p :=
  monomialsCospecialize_of_hasDualMonomials p hasDualMonomialsOffCenter (hasDualMonomialsOverCenter_of_chartPrimeMonomialsCutBoundary p hP)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
