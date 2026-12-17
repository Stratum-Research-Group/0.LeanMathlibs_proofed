import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionUnderBlowup
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem codimLEPreservedByStableBlowup_of_unitMem (ha : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CodimLEStableUnderBlowup k) (hb : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitMemOfCodimZero k) (hc : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CodimZeroOfUnitRadius k) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.CodimLEPreservedByStableBlowup k := by
  intro K _ _ j F W V c hW hV hI w hw
  exact ⟨ha K j F W V c hW hV hI w hw, hb K j F W V c hW hV hI w hw, hc K j F W V c hW hV hI w hw⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
